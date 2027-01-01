// A cart is a list of lines (product, (quantity, price of one)). A product is a number.
nat(n: int)<decides> := { n >= 0; n };
positive(n: int)<decides> := { n > 0; n };
cart(c: any)<decides> := if (c = ()) then { c } else {
  exists product, quantity, price, others {
    c = ((product, (quantity, price)), others);
    int[product]; positive[quantity]; nat[price]; cart[others]; c } };

total(c: cart): nat := if (c = ()) then { 0 } else { c[0][1][0] * c[0][1][1] + total(c[1]) };
how_many(k: int, c: cart): nat := if (c = ()) then { 0 } else {
  (if (c[0][0] = k) then { c[0][1][0] } else { 0 }) + how_many(k, c[1]) };
cost_of(k: int, c: cart): nat := if (c = ()) then { 0 } else {
  (if (c[0][0] = k) then { c[0][1][0] * c[0][1][1] } else { 0 }) + cost_of(k, c[1]) };

// After removing, the product is gone, its cost is off the total, and any other product k stays.
without(k: any, product: any, c: any) := ((d: cart)<decides> => {
  int[k]; int[product]; cart[c];
  how_many(product, d) = 0;
  total(d) + cost_of(product, c) = total(c);
  how_many(k, d) = (if (k = product) then { 0 } else { how_many(k, c) });
  d });
remove(k: int, product: int, c: cart): without(k, product, c) :=
  if (c = ()) then { () }
  else { if (c[0][0] = product) then { remove(k, product, c[1]) }
  else { (c[0], remove(k, product, c[1])) } };

// After adding, the total is higher by n times the price, there are n more of the product,
// and as many as before of any other product k. If there was none of it, removing it gives c again.
with_more(k: any, product: any, n: any, price: any, c: any) := ((d: cart)<decides> => {
  int[k]; int[product]; positive[n]; nat[price]; cart[c];
  total(d) = total(c) + n * price;
  how_many(k, d) = how_many(k, c) + (if (k = product) then { n } else { 0 });
  if (how_many(product, c) = 0) then { remove(0, product, d) = c } else { 0 };
  d });
add(k: int, product: int, n: positive, price: nat, c: cart): with_more(k, product, n, price, c) :=
  if (c = ()) then { ((product, (n, price)), ()) }
  else { if (c[0][0] = product; c[0][1][1] = price) then { ((product, (c[0][1][0] + n, price)), c[1]) }
  else { (c[0], add(k, product, n, price, c[1])) } };

// Adding something that wasn't in the cart, and removing it again, gives the cart as it was.
undone(product: any, n: any, price: any, c: any) := ((u: int)<decides> => {
  int[product]; positive[n]; nat[price]; cart[c];
  if (how_many(product, c) = 0) then { remove(0, product, add(0, product, n, price, c)) = c } else { 0 };
  u });
add_then_remove(product: int, n: positive, price: nat, c: cart): undone(product, n, price, c) := 0;
0
