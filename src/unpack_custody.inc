require custody.owner == spl.key else 18
require custody.delegate_option <= 1 else 18
require custody.native_option <= 1 else 18
require custody.close_authority_option <= 1 else 18
require custody.token_state >= 1 else 18
require custody.token_state <= 2 else 18
