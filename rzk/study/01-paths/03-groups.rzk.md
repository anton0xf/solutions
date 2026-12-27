# 1.3. Paths and group isomorphisms
[Study plan](../plan.md#groups) · Uses [1.1](01-paths.rzk.md).

In 1.2 a path of types moved a label. A group has a multiplication as
well as a carrier. What stops a path of groups from scrambling the table?
For example, exchanging 0 and 1 preserves the underlying two-element set
but fails to preserve addition modulo two. Test it on 0 + 0.

## 1.3.1. Read the structure
We bundle a carrier, multiplication, unit, inverse and laws. The first
law says the carrier is a set. That still allows paths between *groups*
to have interesting behavior. We use both unit and inverse laws to keep
the definition familiar.

![The group is a nested dependent pair whose later fields use earlier ones.](figures/1.3.1-fields.svg)

```rzk
#lang rzk-1

#def SetLaw (A : U) : U :=
  (x y : A) → (p q : x = y) → p = q

#def Laws (A : U) (m : A → A → A) (e : A) (i : A → A) : U :=
  Σ (_ : SetLaw A) ,
  Σ (_ : (x y z : A) → m (m x y) z = m x (m y z)) ,
  Σ (_ : (x : A) → m e x = x) ,
  Σ (_ : (x : A) → m x e = x) ,
  Σ (_ : (x : A) → m (i x) x = e) ,
  ((x : A) → m x (i x) = e)

#def Group : U :=
  Σ (A : U) , Σ (m : A → A → A) , Σ (e : A) ,
  Σ (i : A → A) , Laws A m e i

#def carrier (G : Group) : U := first G
#def mul (G : Group) : carrier G → carrier G → carrier G :=
  first (second G)
```

Recover the remaining operations. Count how many fields you skip.

```rzk
#def neutral (G : Group) : carrier G := ?neutral
#def inverse-op (G : Group) : carrier G → carrier G := ?inverseOp
```

## 1.3.2. Package an isomorphism
An invertible map preserving multiplication automatically preserves the
unit and inverses. We record just the two inverse equations and the
multiplication equation. Build the identity example first.

![An isomorphism preserves multiplication. Compare both routes from G × G to H.](figures/1.3.2-product.svg)

```rzk
#def Iso (G H : Group) : U :=
  Σ (f : carrier G → carrier H) ,
  Σ (g : carrier H → carrier G) ,
  Σ (_ : (x : carrier G) → g (f x) = x) ,
  Σ (_ : (y : carrier H) → f (g y) = y) ,
  ((x y : carrier G) → f (mul G x y) = mul H (f x) (f y))

#def identity-iso (G : Group) : Iso G G := ?identityIso
```

## 1.3.3. Read an isomorphism from a path
Keep G fixed and let H vary. Which example above handles reflexivity?
Then check what the forward map does at reflexivity. Use the identity
map explicitly in 1.3.2 so the last check computes.

![A path between groups induces a map between their carriers.](figures/1.3.3-underlying.svg)

```rzk
#def path-iso (G H : Group) (p : G = H) : Iso G H := ?pathIso

#def at-rest (G : Group) (x : carrier G)
  : first (path-iso G G refl) x = x := ?atRest
```

[Next, try the reverse direction on a coordinate swap](04-swap.rzk.md).
