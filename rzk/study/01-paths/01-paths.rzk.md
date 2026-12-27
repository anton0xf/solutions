# 1.1. What can a path do?
[Study plan](../plan.md#paths)

Suppose a program carries a value of type P(x). An equality p from x to y
lets us reuse it at type P(y). If x and y coincide, the input and output
types agree. Must the value stay the same? Keep this question for the
[next worksheet](02-loops.rzk.md).

```rzk
#lang rzk-1
```

## 1.1.1. Read path induction
Fix x. To construct C(y, p) for every endpoint y and path p from x to y,
`idJ` asks for C(x, refl). Its six arguments are the type, starting point,
goal family, reflexive case, endpoint and path.

For example, applying a function to both ends of a path gives a path
between the results. At reflexivity the two results coincide.

![Follow p and q from x to z. How could you travel back?](figures/1.1.1-routes.svg)

```rzk
#def map-path (A B : U) (f : A → B) (x y : A) (p : x = y)
  : f x = f y
  := idJ (A , x , \ z q → f x = f z , refl , y , p)
```

Reverse a path. Then follow p by q. For the latter, fix p and vary
the endpoint of q. What can you return when q is reflexivity?

```rzk
#def reverse-path (A : U) (x y : A) (p : x = y)
  : y = x
  := ?reverse

#def join-path (A : U) (x y z : A) (p : x = y) (q : y = z)
  : x = z
  := ?join
```

## 1.1.2. Predict which side computes
Try reflexivity for both laws. For the remaining goal, let the endpoint
of p vary. If you change which argument you induct on in 1.1.1, try again.

![The stationary step can occur before or after p.](figures/1.1.2-units.svg)

```rzk
#def join-right (A : U) (x y : A) (p : x = y)
  : join-path A x y y p refl = p
  := ?rightUnit

#def join-left (A : U) (x y : A) (p : x = y)
  : join-path A x x y refl p = p
  := ?leftUnit
```

## 1.1.3. Carry a value
For transport, the goal family returns a function. When the path is
reflexivity we can use the identity function.

![Transport along p carries a value from the fiber P(x) to P(y).](figures/1.1.3-transport.svg)

```rzk
#def carry (A : U) (P : A → U) (x y : A) (p : x = y)
  : P x → P y
  := idJ (A , x , \ z q → P x → P z , \ u → u , y , p)

#def carry-back (A : U) (P : A → U) (x y : A) (p : x = y) (u : P x)
  : carry A P y x (reverse-path A x y p) (carry A P x y p u) = u
  := ?back
```

We can always undo transport. Does that force every trip around a loop
to act as the identity? Think of a reversible operation on two values.
