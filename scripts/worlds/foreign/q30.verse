// Price of an order: quantities times prices, item by item.
nats(xs: tuple)<decides> := for (x: xs) { int[x] >= 0; x };

order_total(quantities: nats, prices: nats)<decides>: int := {
  quantities[0];
  var sum := 0;
  for (i: int; q := quantities[i]) { set sum = sum + q * prices[i] };
  shipping := if (sum >= 5000) then { 0 } else { 495 };
  sum + shipping
};

(order_total[(2, 1, 3), (999, 2500, 150)], order_total[(1,), (5,)])
