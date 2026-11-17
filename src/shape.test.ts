import { describe, expect, it } from "vite-plus/test";
import {
  anyShape,
  arrayShape,
  charShape,
  countText,
  intShape,
  isEmpty,
  join,
  many,
  maybe,
  meet,
  never,
  once,
  plus,
  power,
  referenceShape,
  shapeText,
  times,
  tupleItems,
  tupleShape,
  within,
} from "./shape.ts";

const pair = tupleShape([intShape, intShape]);

describe("shapes", () => {
  it("keep characters apart from integers and tuples", () => {
    expect(within(charShape, intShape)).toBe(false);
    expect(within(intShape, charShape)).toBe(false);
    expect(within(charShape, charShape)).toBe(true);
    expect(within(charShape, join(intShape, charShape))).toBe(true);
    expect(within(join(intShape, charShape), charShape)).toBe(false);
    expect(within(tupleShape([charShape, charShape]), arrayShape(charShape))).toBe(true);
    expect(within(tupleShape([charShape]), arrayShape(intShape))).toBe(false);
    expect(shapeText(join(charShape, intShape))).toBe("int | char");
    expect(shapeText(join(charShape, charShape))).toBe("char");
    expect(isEmpty(meet(charShape, intShape))).toBe(true);
    expect(isEmpty(meet(charShape, pair))).toBe(true);
    expect(shapeText(meet(join(intShape, charShape), charShape))).toBe("char");
    expect(isEmpty(charShape)).toBe(false);
    expect(tupleItems(join(charShape, tupleShape([intShape])), 1)?.sure).toBe(false);
  });

  it("prints unions in a normal form", () => {
    expect(shapeText(join(pair, intShape))).toBe("int | (int, int)");
    expect(shapeText(join(pair, tupleShape([intShape, pair])))).toBe("(int, int | (int, int))");
    expect(shapeText(tupleShape([intShape]))).toBe("(int,)");
    expect(shapeText(arrayShape(join(intShape, pair)))).toBe("[](int | (int, int))");
    expect(shapeText(referenceShape([1, 2]))).toBe("ref");
  });

  it("meets as an equation leaves values, empty when they cannot be equal", () => {
    expect(shapeText(meet(join(intShape, pair), pair))).toBe("(int, int)");
    expect(isEmpty(meet(intShape, pair))).toBe(true);
    expect(shapeText(meet(arrayShape(intShape), tupleShape([anyShape, anyShape])))).toBe(
      "(int, int)",
    );
    expect(meet(anyShape, pair)).toBe(pair);
  });

  it("widens deep tuples to any", () => {
    let nested = intShape;
    for (let depth = 0; depth < 6; depth++) nested = join(tupleShape([nested]), intShape);
    expect(shapeText(nested)).toContain("any");
  });

  it("tells which checks surely hold", () => {
    expect(within(intShape, join(intShape, pair))).toBe(true);
    expect(within(join(intShape, pair), intShape)).toBe(false);
    expect(within(anyShape, intShape)).toBe(false);
    expect(tupleItems(pair, 2)?.sure).toBe(true);
    expect(tupleItems(join(pair, intShape), 2)?.sure).toBe(false);
    expect(tupleItems(intShape, 2)).toBeNull();
  });
});

describe("counts", () => {
  it("adds for choices and multiplies for sequences", () => {
    expect(countText(plus(once, once))).toBe("2..2");
    expect(countText(times(maybe, many))).toBe("iterates");
    expect(countText(plus(once, many))).toBe("1..∞");
    expect(countText(times(never, many))).toBe("fails");
    expect(countText(maybe)).toBe("decides");
    expect(power(2, Infinity)).toBe(Infinity);
    expect(power(1, Infinity)).toBe(1);
    expect(power(0, 0)).toBe(1);
  });
});
