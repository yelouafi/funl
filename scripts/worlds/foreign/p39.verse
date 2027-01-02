// Apply a list of pricing rules to a price, one after another, never below zero.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
rule := type{(:nat) => :int};

bulk(price: nat): int := if (price > 1000) then { price - 150 } else { price };
coupon(amount: nat) := ((price: nat) => price - amount);
giftWrap(price: nat): int := price + 50;

finalPrice(price: nat, rules: array[rule]): nat := {
  var now := price;
  for (r: rules) {
    next := r[now];
    set now = if (next < 0) then { 0 } else { next }
  };
  now
};

(finalPrice(1200, (bulk, coupon(200), giftWrap)), finalPrice(80, (coupon(100), giftWrap)))
