var reserve_total:u128 = 0
for d in 0..2
    view mut credit = market.credits[d] as Credit
        view mut bucket = market.reserves[d] as Reserve
            require bucket.id == market_id else 34
            require bucket.liened == 0 else 34
            require bucket.impaired == 0 else 34
            require bucket.earnings == 0 else 34
            require bucket.fresh == credit.fresh else 34
            require bucket.consumed == credit.spent else 34
            require credit.spent == credit.receivable else 34
            require is_zero(credit.liabilities) == 1 else 34
            require credit.rate == scale else 34
            require credit.exact == credit.bound else 34
            require credit.exact <= bucket.fresh else 34
            require bucket.fresh % scale == 0 else 34
            if bucket.fresh > 0
                require bucket.status == 1 else 34
                require bucket.expiry > resolved_at else 34
            else
                if bucket.consumed == 0
                    require bucket.status == 0 else 34
                else
                    require bucket.status == 2 else 34
                end
            end
            if d == domain
                require credit.exact == face else 34
                if face != 0
                    require credit.spent == 0 else 34
                    require loss * scale <= bucket.fresh else 34
                end
                if consume != 0
                    credit.bound = 0
                    credit.exact = 0
                    credit.fresh = credit.fresh - consume
                    credit.spent = consume
                    credit.receivable = consume
                    credit.epoch = credit.epoch + 2
                    bucket.fresh = bucket.fresh - consume
                    bucket.consumed = consume
                    if bucket.fresh == 0
                        bucket.status = 2
                    end
                end
            else
                require credit.exact == 0 else 34
                require credit.spent == 0 else 34
            end
            require bucket.fresh == credit.fresh else 34
            reserve_total = reserve_total + bucket.fresh
        endview
    endview
done
require reserve_total == market.backing - consume else 34
