# 3.1. Read a square
[Study plan](../plan.md#square)

A naturality square has two routes from the same source to the same target.
Which operation from 1.1 would require reversing a directed interval?
Before comparing composites, can we recover the four arrows and a diagonal
from a single map σ? Work in an arbitrary type A. We have no composition yet.

```rzk
#lang rzk-1

#def Δ¹ : 2 → TOPE := \ t → TOP
#def Square : (2 × 2) → TOPE := \ p → TOP

#def edge (A : U) (x y : A)
  : U
  := (t : Δ¹) → A [t ≡ 0₂ ↦ x , t ≡ 1₂ ↦ y]
```

Read (t, s) as (horizontal, vertical). Both coordinates increase from 0 to 1.

| Height | Left (t = 0) | Right (t = 1) |
| --- | --- | --- |
| s = 1 | c | d |
| s = 0 | a | b |

## Example • bottom edge
To travel from a to b, vary the horizontal coordinate and keep the height
fixed. The two boundary clauses let Rzk check the orientation for us.

```rzk
#def bottom (A : U) (σ : Square → A)
  : edge A (σ (0₂ , 0₂)) (σ (1₂ , 0₂))
  := \ t → σ (t , 0₂)
```

## 3.1.1. Complete both routes
Read each target type before filling the hole. Which coordinate stays fixed?
Try swapping the coordinates in one answer. Which endpoint fails first?

![Both routes go from a at bottom left to d at top right. Neither reverses an edge.](figures/3.1.1-routes.svg)

```rzk
#def right (A : U) (σ : Square → A)
  : edge A (σ (1₂ , 0₂)) (σ (1₂ , 1₂))
  := ?right

#def left (A : U) (σ : Square → A)
  : edge A (σ (0₂ , 0₂)) (σ (0₂ , 1₂))
  := ?left

#def top (A : U) (σ : Square → A)
  : edge A (σ (0₂ , 1₂)) (σ (1₂ , 1₂))
  := ?top
```

## 3.1.2. Find a common diagonal
Go directly from a to d. Can you do this without a case split?

![The common diagonal runs from the origin to the opposite corner.](figures/3.1.2-diagonal.svg)

```rzk
#def diagonal (A : U) (σ : Square → A)
  : edge A (σ (0₂ , 0₂)) (σ (1₂ , 1₂))
  := ?diagonal
```

Predict what happens to each of the five edges when you exchange the axes.
[Use that symmetry to cut the square](02-cut.rzk.md).
