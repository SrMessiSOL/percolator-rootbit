                end
            end
        endview
    endview
endview
if portfolio.bitmap == 0
    store64(market.epochs, 0, epoch + 1)
    store64(portfolio.epochs, 16, epoch + 1)
end
