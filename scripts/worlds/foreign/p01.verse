// The total of a shopping cart, in cents, with free shipping from 50.00.
nat(n: int)<decides> := { n >= 0; n };
array(t: type) := ((a: tuple)<decides> => for (x: a) { t[x] });
line := type{(:string, :nat, :nat)};

cartTotal(cart: array[line], shipping: nat): int := {
  var sum := 0;
  for ((_, quantity: int, price: int) = cart[i: int]) {
    set sum = sum + quantity * price
  };
  if (sum >= 5000) then { sum } else { sum + shipping }
};

cartTotal((("pen", 3, 120), ("notebook", 2, 450), ("bag", 1, 2999)), 499)
