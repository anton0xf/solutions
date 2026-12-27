# 1.4. A loop of groups
[Study plan](../plan.md#swap) · Uses [1.3](03-groups.rzk.md).

Can an automorphism move a point while leaving the multiplication table
intact? Try the Klein four-group, pairs of bits with componentwise XOR.
Swapping coordinates sends (0, 1) to (1, 0). Check the product of those
two elements before and after the swap.

## 1.4.1. Exchange the factors
The same argument works for G × G with any group G. We take the usual
product laws as an input L to focus on the symmetry. Multiplication,
the unit and inverses are fixed componentwise.

![Track each coordinate through two successive exchanges.](figures/1.4.1-exchange.svg)

```rzk
#lang rzk-1

#def PairOf (A : U) : U := Σ (_ : A) , A

#def twice (G : Group) : U := PairOf (carrier G)

#def times (G : Group) (u v : twice G) : twice G :=
  (mul G (first u) (first v) , mul G (second u) (second v))

#def zero-pair (G : Group) : twice G := (neutral G , neutral G)

#def invert-pair (G : Group) (u : twice G) : twice G :=
  (inverse-op G (first u) , inverse-op G (second u))

#def ProductLaws (G : Group) : U :=
  Laws (twice G) (times G) (zero-pair G) (invert-pair G)

#def double-group (G : Group) (L : ProductLaws G) : Group :=
  (twice G , (times G , (zero-pair G , (invert-pair G , L))))

#def swap (G : Group) (u : twice G) : twice G := ?swap

#def swap-back (G : Group) (u : twice G)
  : swap G (swap G u) = u := ?swapBack

#def swap-mul (G : Group) (u v : twice G)
  : swap G (times G u v) = times G (swap G u) (swap G v) := ?swapMul
```

## 1.4.2. Build the automorphism
Use the coordinate exchange as both maps. Which earlier proof can you
use twice? Would this work for two different factors without changing
the target group?

![The two orders of swapping and multiplying give the same pair.](figures/1.4.2-automorphism.svg)

```rzk
#def exchange (G : Group) (L : ProductLaws G)
  : Iso (double-group G L) (double-group G L) := ?exchange
```

## 1.4.3. Turn the symmetry into a loop
Path induction gave us path-iso. Going backwards requires more.
We take a local instance of the structure identity principle as input.
It supplies a path and a computation rule saying that reading the path
recovers the chosen forward map pointwise. A bare path would be useless
here because reflexivity is always available. We do not prove this
principle or assume it globally.

![The witness relates a loop of groups to the chosen coordinate exchange.](figures/1.4.3-realization.svg)

```rzk
#def Realize (G H : Group) (f : Iso G H) : U :=
  Σ (p : G = H) , ((x : carrier G) → first (path-iso G H p) x = first f x)

#def SwapWitness (G : Group) (L : ProductLaws G) : U :=
  Realize (double-group G L) (double-group G L) (exchange G L)

#def swap-loop (G : Group) (L : ProductLaws G) (w : SwapWitness G L)
  : double-group G L = double-group G L := ?swapLoop
```

## 1.4.4. Detect the loop
Read the first coordinate of the image of (x, y). For reflexivity this
returns x. For the swap it returns y. Use the computation rule in w
for the second claim. As in 1.2, E stands for any desired conclusion.

![Watching only the first coordinate distinguishes the two actions when x and y differ.](figures/1.4.4-watch.svg)

```rzk
#def watch (G : Group) (L : ProductLaws G) (x y : carrier G)
  (p : double-group G L = double-group G L) : carrier G :=
  first (first (path-iso (double-group G L) (double-group G L) p) (x , y))

#def moved (G : Group) (L : ProductLaws G) (w : SwapWitness G L)
  (x y : carrier G) : watch G L x y (swap-loop G L w) = y := ?moved

#def nontrivial (G : Group) (L : ProductLaws G) (w : SwapWitness G L)
  (x y : carrier G) (E : U) (distinct : (x = y) → E)
  (same : refl =_{double-group G L = double-group G L} swap-loop G L w)
  : E := ?nontrivial
```

Why does this argument fail for the trivial group? Which type in this
example has two distinguishable paths, and which one satisfies SetLaw?

[Continue with centers of contraction in 2.1](../02-contractibility/01-centers.rzk.md).
