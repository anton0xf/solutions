# 3.3. Glue two triangles
[Study plan](../plan.md#glue)

Suppose we know the two triangles but have forgotten the original square.
How much of it can we recover? Prescribing just the four outside edges
would allow a different interior. Instead, prescribe each entire half.

## 3.3.1. Check the overlap
Take two triangles with a common diagonal h. At a point (t, t), compute
what each triangle returns using its boundary clauses. Do you need a
path between the two triangles?

![At any point on the diagonal, the two boundary clauses give the same value of h.](figures/3.3.1-overlap.svg)

```rzk
#lang rzk-1

#def agree (A : U) (a b c d : A)
  (f : edge A a b) (g : edge A b d)
  (u : edge A a c) (v : edge A c d) (h : edge A a d)
  (L : triangle A a b d f g h) (H : triangle A a c d u v h)
  (t : Δ¹)
  : L (t , t) = H (t , t)
  := ?agree
```

## 3.3.2. Cover the square
For each (t, s), decide which triangle can accept those coordinates.
On the other half, remember how you placed the upper triangle in
[worksheet 3.2](02-cut.rzk.md). Why is the overlap harmless even though
both inequalities hold there?

![The two closed triangles cover the square and overlap along their entire diagonal.](figures/3.3.2-cover.svg)

```rzk
#def glue (A : U) (a b c d : A)
  (f : edge A a b) (g : edge A b d)
  (u : edge A a c) (v : edge A c d) (h : edge A a d)
  (L : triangle A a b d f g h) (H : triangle A a c d u v h)
  : (p : Square) → A
    [ second p ≤ first p ↦ L p
    , first p ≤ second p ↦ H (second p , first p)]
  := ?glue
```

<details>
<summary>Hint for 3.3.2</summary>

Use a lambda with a pair pattern and a two-branch <code>recOR</code>.
Rzk checks agreement on the overlap by computation. Would a separate
proof of pointwise equality suffice for that check?

</details>

**Optional.** Start with σ, cut it, and glue the pieces. State a pointwise
round-trip law. Try proving it separately on each half before trying
the whole square. Where might function extensionality enter if you
asked for equality of maps instead?
