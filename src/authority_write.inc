view mut profile = tail(market)[index] as AuthoritySlot
    if rotate_cold == 1
        profile.cold_0 = next_0
        profile.cold_1 = next_1
        profile.cold_2 = next_2
        profile.cold_3 = next_3
    end
    if rotate_insurance == 1
        profile.insurance_0 = next_0
        profile.insurance_1 = next_1
        profile.insurance_2 = next_2
        profile.insurance_3 = next_3
    end
    if rotate_operator == 1
        profile.operator_0 = next_0
        profile.operator_1 = next_1
        profile.operator_2 = next_2
        profile.operator_3 = next_3
    end
    if rotate_backing == 1
        profile.backing_0 = next_0
        profile.backing_1 = next_1
        profile.backing_2 = next_2
        profile.backing_3 = next_3
    end
    if rotate_oracle == 1
        profile.oracle_0 = next_0
        profile.oracle_1 = next_1
        profile.oracle_2 = next_2
        profile.oracle_3 = next_3
    end
endview
