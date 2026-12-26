require custody.delegate_option == 0 else 28
require custody.close_authority_option == 0 else 28
validate_pda custody
require amount <= 18446744073709551615 else 24
let qty:u64 = u64(amount)
