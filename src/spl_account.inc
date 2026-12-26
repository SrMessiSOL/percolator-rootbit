# Checked classic SPL layout. Decode COption tags before interpreting authority.
record SplAccount mint:pubkey authority:pubkey balance:u64 delegate_option:u32 delegate_key:pubkey token_state:u8 native_option:u32 reserve:u64 allowance:u64 close_authority_option:u32 close_key:pubkey
