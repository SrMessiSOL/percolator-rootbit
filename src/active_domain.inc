    if old_loss != old_backing
        # A fractional move can cost the other portfolio one atom and
        # credit this one zero. Only the opposite domain can hold that
        # backing. This portfolio has neither prior loss nor a new flow.
        require flow == 0 else 34
        require old_loss == 0 else 34
        require market.positive == 0 else 34
        side_domain = 1 - side
    end
end
