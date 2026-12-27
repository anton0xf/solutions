# 2.2. Paths in a contractible type
[Study plan](../plan.md#path-spaces) · Uses [2.1](01-centers.rzk.md).

In 2.1 the destination could vary. Now fix both x and y. To contract
their path type we need an extra hypothesis. We assume the ambient
type is contractible, so via-center gives us a candidate center.

```rzk
#lang rzk-1
```

## 2.2.1. Cancel a detour
When y is x, the route through c runs backwards along a path and
then forwards along the same path. Prove a general cancellation lemma
before substituting the path from c to x.

![The detour starts at x, runs back to c, then returns to x.](figures/2.2.1-detour.svg)

```rzk
#def back-and-forth (A : U) (c x : A) (p : c = x)
  : join-path A x c x (reverse-path A c x p) p = refl := ?cancel

#def via-self (A : U) (C : Contractible A) (x : A)
  : via-center A C x x = refl := ?viaSelf
```

## 2.2.2. Compare the chosen route with any path
Let y vary temporarily. For a path p from x to y, what remains of
the comparison when p is reflexivity? Use the previous lemma there.
Package the result with your chosen center.

![Compare the chosen route through c with an arbitrary path p from x to y.](figures/2.2.2-compare.svg)

```rzk
#def compare-route (A : U) (C : Contractible A) (x y : A) (p : x = y)
  : via-center A C x y = p := ?compareRoute

#def contract-paths (A : U) (C : Contractible A) (x y : A)
  : Contractible (x = y) := ?contractPaths
```

## 2.2.3. Compare two arbitrary paths
The SetLaw field from [1.3](../01-paths/03-groups.rzk.md) asks for
equality of any two parallel paths. Apply 2.1.1 one level higher.
Which part of contract-paths would SetLaw alone fail to supply?

![Treat p and q as points of the path type, with the route via c as center.](figures/2.2.3-parallel.svg)

```rzk
#def contractible-set (A : U) (C : Contractible A)
  : SetLaw A := ?contractibleSet
```

[Next, ask what counts as a solution](03-witnesses.rzk.md).
