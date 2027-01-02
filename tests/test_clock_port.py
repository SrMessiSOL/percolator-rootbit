"""A separate synthetic packed-record example, no protocol-specific names."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"tools"))
from port_cli import lower

RECORDS = """
svm_struct Registry marker "REGY" error Fault.marker where
  | mode : u8 @ 4
  | spare : u8 @ 5
  | flags : u16 @ 6
  | duration : u64 @ 8
  | updated : u64 @ 16
  | extra : u64 @ 24
"""
CONSTANTS = """
def OPEN : UInt8 := 3
def CLOSED : UInt8 := 4
namespace Fault
def marker : UInt64 := 120
def distinct : UInt64 := 121
def phase : UInt64 := 122
def wait : UInt64 := 123
end Fault
"""
HANDLER = """
namespace Sample
accounts Stop := registry
structure Snapshot where
  (a : UInt8) (b : UInt16) (last delay : UInt64)
open Stop in
@[inline] def stop (_ : UInt64) : Handler 1 (Fin Stop.count) 1 Snapshot Unit where
  targets := fun _ => registry
  specs := [(registry, Registry.account { writable := true })]
  errAlias := Fault.distinct
  read := do
    check ((← ixLen) == 1) Err.invalidInstructionData
    check ((← Registry.q.mode registry) == OPEN) Fault.phase
    let packed ← word registry 0
    return ⟨← Registry.q.spare registry, (packed >>> 48).toUInt16, ← Registry.q.updated registry, ← Registry.q.duration registry⟩
  compute := fun s t => Scalar.require (s.last <= t && s.delay < t - s.last) Fault.wait
  fields := fun _ s _ _ => Registry.set [.header CLOSED s.a s.b]
  event := fun s t _ => ⟨41, t, s.last, 0, 0⟩
def stopEntry (input : Ptr) : SolanaM Unit := dsl_entry exactly stop LeanSVM.getClockSlot 1 input
end Sample
"""
PROFILE = dict(program="close_registry", roles={"registry":"registry"},fields={"mode":"mode","duration":"duration","updated":"updated"},
               gaps=["header","tail"], alias_symbol="Fault.distinct",alias_code=121,instruction_error=30,rent_error=31)
expected = f"""program close_registry
checked integers
input tag:u8
account registry mut owned magic:u32 mode:u8 header:opaque3 duration:u64 updated:u64 tail:opaque8
require tag == 41 else 30
require registry.lamports != 0 else 31
require registry.magic == {int.from_bytes(b'REGY','little')} else 120
require registry.mode == 3 else 122
let now:u64 = clock_slot()
require registry.updated <= now else 123
require registry.duration < now - registry.updated else 123
registry.mode = 4
log64(41, now, registry.updated, 0, 0)
accept
"""
actual = lower(HANDLER,RECORDS,CONSTANTS,PROFILE)
assert actual == expected,actual
separate = (HANDLER.split("def stopEntry")[0].replace("namespace Sample", "namespace Sample.App.Stop")
            .replace("fun _ s _ _", "fun _ s tick _").replace("s.a s.b]", "s.a s.b, .extra tick]")
            + "end Sample.App.Stop\n")
dispatcher = """
import Sample.App.Stop
namespace Sample
open Sample.App
def App.Stop.stopEntry (input : Ptr) : SolanaM Unit :=
  dsl_entry exactly stop LeanSVM.getClockSlot 1 input
def rows : OpcodeRows := [(Tags.stopNow, Stop.stopEntry)]
def program (input : Ptr) : SolanaM Unit :=
  unroll_entry (dispatchRows rows Err.invalidInstructionData input)
end Sample
"""
constants = CONSTANTS + "\nnamespace Tags\ndef stopNow : UInt8 := 41\nend Tags\n"
profile = dict(PROFILE, fields={**PROFILE["fields"],"extra":"deadline"}, gaps=["header"])
timed = lower(separate, RECORDS, constants, profile, dispatcher=dispatcher)
assert timed == expected.replace("tail:opaque8","deadline:u64").replace("log64(", "registry.deadline = now\nlog64(")
for invalid in (dispatcher.replace("Tags.stopNow", "40"),
                dispatcher.replace("Stop.stopEntry)", "Stop.otherEntry)"),
                dispatcher.replace("dsl_entry exactly", "dsl_entry"),
                dispatcher.replace("stop LeanSVM", "start LeanSVM"),
                dispatcher.replace("1 input", "1 input\n  extraEffect"),
                dispatcher.replace("dispatchRows rows", "dispatchRows otherRows")):
    try:
        lower(separate, RECORDS, constants, profile, dispatcher=invalid)
    except ValueError:
        pass
    else:
        raise AssertionError("unmatched dispatcher accepted")
for change in (HANDLER.replace("s.a s.b","s.b s.b"), HANDLER.replace(">>> 48",">>> 40"),
               HANDLER.replace("Scalar.require","Scalar.pure")):
    try:
        lower(change,RECORDS,CONSTANTS,PROFILE)
    except ValueError:
        pass
    else:
        raise AssertionError("unsupported snapshot accepted")
Path(sys.argv[1]).write_text(actual,encoding="utf8")
print("Independent scalar snapshot emitted; invalid projections and header effects rejected")
