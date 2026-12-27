# 2.1. Centers of contraction
[Study plan](../plan.md#centers) · Uses [1.1](../01-paths/01-paths.rzk.md) and [1.2](../01-paths/02-loops.rzk.md).

What would count as a unique solution when equality itself has structure?
Choose a solution c and a way to identify it with every solution. We will
see in 2.2 how much this already implies about the identifications.

```rzk
#lang rzk-1

#def Contractible (A : U) : U :=
  Σ (c : A) , ((x : A) → c = x)
```

## 2.1.1. Connect two solutions
If both x and y are connected to c, we can travel from x to y through c.
Which leg needs reversing? Use reverse-path and join-path from 1.1.
Keep this particular route for the next worksheet.

![A contraction points out from the center c to both endpoints.](figures/2.1.1-center.svg)

```rzk
#def via-center (A : U) (C : Contractible A) (x y : A)
  : x = y := ?viaCenter
```

## 2.1.2. Let the endpoint vary
Fix x. A trip records both its destination y and the path taken.
Use the stationary trip as the center. For the contraction, first
treat y and p separately so that path induction applies directly.

![Each trip remembers its own endpoint and a path to that endpoint.](figures/2.1.2-trips.svg)

```rzk
#def Trip (A : U) (x : A) : U := Σ (y : A) , (x = y)

#def contract-trip (A : U) (x y : A) (p : x = y)
  : (x , refl) =_{Trip A x} (y , p) := ?contractTrip

#def trips (A : U) (x : A) : Contractible (Trip A x) := ?trips
```

## 2.1.3. Revisit the circle
Specialize contract-trip to the generating loop from 1.2. What stops you
from applying map-path to the second projection to get refl = turn?
Write down the type of the second projection for an arbitrary trip.

![The stationary trip and a full turn are compared in Trip, where the endpoint may vary.](figures/2.1.3-circle.svg)

```rzk
#def round-trip
  : (north , refl) =_{Trip Circle north} (north , turn) := ?roundTrip
```

**Optional.** Apply map-path to the first projection of contract-trip.
Prove by path induction that the resulting path is p when contract-trip
uses reflexivity in its base case. Where did the loop go?

[Next, keep both endpoints fixed](02-paths.rzk.md).
