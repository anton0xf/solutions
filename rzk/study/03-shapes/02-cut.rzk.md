# 3.2. Cut along the diagonal
[Study plan](../plan.md#cut)

The bottom and right edges trace a → b → d. To relate them to a → d,
keep the part of the square below the diagonal, including the diagonal itself.

```rzk
#lang rzk-1

#def Δ² : (2 × 2) → TOPE := \ (t , s) → s ≤ t

#def triangle (A : U) (x y z : A)
  (f : edge A x y) (g : edge A y z) (h : edge A x z)
  : U
  := (p : Δ²) → A
    [ second p ≡ 0₂ ↦ f (first p)
    , first p ≡ 1₂ ↦ g (second p)
    , first p ≡ second p ↦ h (first p)]
```

Check the corner (1, 0) by hand. Two clauses apply there.
Which endpoint of f must agree with which endpoint of g?

## 3.2.1. The lower triangle
Use σ itself on the smaller domain. The type checks all three edges,
including the diagonal from [worksheet 3.1](01-square.rzk.md).

![The lower triangle has vertices a, b and d. Its diagonal is the third edge.](figures/3.2.1-lower.svg)

```rzk
#def lower (A : U) (σ : Square → A)
  : triangle A (σ (0₂ , 0₂)) (σ (1₂ , 0₂)) (σ (1₂ , 1₂))
      (bottom A σ) (right A σ) (diagonal A σ)
  := ?lower
```

## 3.2.2. The upper triangle
Keep the same parameter domain Δ². This time its corner (1, 0) must
land at c. Find a change of coordinates that fixes the diagonal.

![Send the corner (1, 0) of the parameter triangle to c while keeping both ends of the diagonal fixed.](figures/3.2.2-upper.svg)

```rzk
#def upper (A : U) (σ : Square → A)
  : triangle A (σ (0₂ , 0₂)) (σ (0₂ , 1₂)) (σ (1₂ , 1₂))
      (left A σ) (top A σ) (diagonal A σ)
  := ?upper
```

Both triangles have the same third edge. What would be lost if the
third edges only shared their endpoints? [Try gluing them](03-glue.rzk.md).
