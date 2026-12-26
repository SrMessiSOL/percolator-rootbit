require user.owner == spl.key else 18
require user.delegate_option <= 1 else 18
require user.native_option <= 1 else 18
require user.close_authority_option <= 1 else 18
require user.token_state >= 1 else 18
require user.token_state <= 2 else 18
