# 1.2. Detect a loop with a switch
[Study plan](../plan.md#loops)

Imagine two wires running around a ring. Join each end to its own start
or cross the connections at the seam. Follow one wire for a full turn.
In both cases you return to the same position on the ring. Which wire
are you on?

```rzk
#lang rzk-1

#data Bit := off | on

#data Circle := north | turn : north =_{Circle} north
```

The circle has a point constructor and a path constructor. Both `turn`
and `refl` run from north to north. Why can't we use path induction
to show they agree? In [1.1.1](01-paths.rzk.md) the second endpoint
varied. Try writing the goal p = refl when p goes from north to an
arbitrary y. Do the two sides even have the same type?

## 1.2.1. Distinguish the wire labels
If off equalled on, transporting the unique value of Unit along that
equality could produce a value of any requested type E. We use this
form of contradiction throughout.

![A hypothetical equality of labels would transport a value of Unit into E.](figures/1.2.1-labels.svg)

```rzk
#def label (E : U) (b : Bit) : U
  := match b (off ⇒ Unit | on ⇒ E)

#def separate (E : U) (p : off = on) : E
  := ?separate
```

## 1.2.2. Detect a nontrivial path in the universe
A path s from Bit to itself lives in U. Observe it by carrying off
in the family that assigns each type to itself.

![The same input has two different observed outputs under the stated hypothesis.](figures/1.2.2-observe.svg)

```rzk
#def observe (s : Bit = Bit) : Bit
  := carry U (\ X → X) Bit Bit s off

#def stationary : observe refl = off := refl

#def detect (s : Bit = Bit) (moves : observe s = on)
  (E : U) (same : refl =_{Bit = Bit} s) : E
  := ?detect
```

Hint. Apply observe to same, then use moves. Which two labels would agree?

**Assumption.** We take s and moves as inputs. A function swapping the
labels is easy to write, but its type is Bit → Bit. To obtain s from
that equivalence one could use univalence with its transport rule.
We assume only the indicated behavior at off. No global axiom is added.

## 1.2.3. Transfer the test to the circle
To define a family on Circle, choose its fiber at north and say how the
fiber is identified with itself along turn. The generated recursor takes
exactly these data after the target universe. For straight wiring use
s = refl. For crossed wiring take s and moves from 1.2.2.

The crossed example swaps both labels. The proof only needs the image of off.

![Two possible wirings over one trip around the circle, drawn with the ring cut at north.](figures/1.2.3-seams.svg)

```rzk
#def wires (s : Bit = Bit) : Circle → U := rec-Circle U Bit s

#def read-loop (s : Bit = Bit) (p : north = north) : Bit = Bit
  := map-path Circle U (wires s) north north p

#def read-still (s : Bit = Bit) : read-loop s refl = refl := refl

#def read-turn (s : Bit = Bit) : read-loop s turn = s
  := compute-rec-Circle-turn U Bit s
```

Try replacing the last proof by refl. The recursor computes directly
at the point. Its action on the generating path comes with a proof.

If turn were reflexivity, what would read-loop tell us about s?
First derive the equality needed by detect, then finish the argument.

```rzk
#def collapse (s : Bit = Bit) (same : refl =_{north = north} turn)
  : refl =_{Bit = Bit} s
  := ?collapse

#def distinguish-turn (s : Bit = Bit) (moves : observe s = on)
  (E : U) (same : refl =_{north = north} turn) : E
  := ?distinguish
```

**Optional.** Does returning to the starting wire after two turns show
that two turns equal reflexivity? Try a detector with three wires.

[Next, ask which paths preserve group operations](03-groups.rzk.md).
