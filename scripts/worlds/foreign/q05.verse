// Look a price up in a price list.
entry := type{(:string, :int)};
price_list(es: tuple)<decides> := for (e: es) { entry[e] };

price_of(prices: price_list, name: string)<decides>: int := one {
  e := prices[i: int];
  e[0] = name;
  e[1]
};

menu := (("tea", 250), ("coffee", 320), ("cake", 410));
(price_of[menu, "coffee"], if (p := price_of[menu, "juice"]) then { p } else { 0 - 1 })
