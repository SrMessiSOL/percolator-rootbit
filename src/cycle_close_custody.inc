require user.mint == custody.mint else 27
require user.mint == market.mint else 27
require user.authority == owner.key else 18
require user.token_state == 1 else 18
require user.delegate_option == 0 else 18
require user.close_authority_option == 0 else 18
require custody.authority == authority.key else 28
require custody.token_state == 1 else 28
require custody.delegate_option == 0 else 28
require custody.close_authority_option == 0 else 28
validate_pda custody
