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
How can we build a path that swaps two labels? Start with what we
already have. Transport turns a path of types into a function. Reversing
the path gives an inverse, so the function is an equivalence.

**A. Recognize an equivalence.** We use bi-invertibility from
[the HoTT Book](https://homotopytypetheory.org/book/), §4.3.
We ask separately for a left and a right inverse. The same function
may serve both roles. First prove that the identity has both.

```rzk
#def BiInv (A B : U) (f : A → B) : U :=
  Σ (_ : Σ (g : B → A) , ((x : A) → g (f x) = x)) ,
  (Σ (h : B → A) , ((y : B) → f (h y) = y))

#def Equiv (A B : U) : U := Σ (f : A → B) , BiInv A B f

#def identity-biinv (A : U) : BiInv A A (\ x → x) := ?identityBiInv

#def coerce (A B : U) (p : A = B) : A → B :=
  carry U (\ X → X) A B p

#def coerce-biinv (A B : U) (p : A = B)
  : BiInv A B (coerce A B p) := ?coerceBiInv

#def path-equiv (A B : U) (p : A = B) : Equiv A B :=
  (coerce A B p , coerce-biinv A B p)
```

For coerce-biinv, let B vary in path induction. What happens to coerce
in the reflexive case?

**B. Go backwards.** Univalence says that path-equiv is itself an
equivalence for every A and B. We pass this axiom explicitly as u.
Which inverse supplies a path whose image under path-equiv is e?
Use both fields of that inverse to recover the path and its law together.

```rzk
#def Univalence : U :=
  (A B : U) → BiInv (A = B) (Equiv A B) (path-equiv A B)

#def realize-equiv (u : Univalence) (A B : U) (e : Equiv A B)
  : Σ (p : A = B) , (path-equiv A B p = e) := ?realizeEquiv
```

**C. Build the switch.** Define flip by exchanging off and on. Prove
by cases that flipping twice restores the input. Use this proof twice.

```rzk
#def flip (b : Bit) : Bit := ?flip

#def flip-twice (b : Bit) : flip (flip b) = b := ?flipTwice

#def flip-equiv : Equiv Bit Bit := (flip , ?flipBiInv)
```

**D. Test the switch.** Define s from the path supplied by realize-equiv.
To derive moves, apply map-path to the accompanying equality of
equivalences, observing each forward map at off. The law is a proof.
Rzk cannot compute through the parameter u by reduction alone.

```rzk
#def observe (p : Bit = Bit) : Bit := coerce Bit Bit p off

#def stationary : observe refl = off := refl

#def s (u : Univalence) : Bit = Bit := ?switchPath

#def moves (u : Univalence) : observe (s u) = on := ?moves
```

![Compare the values observed after transport along reflexivity and the switch path.](figures/1.2.2-observe.svg)

If the two paths agreed, what would observe tell us about their outputs?

```rzk
#def detect (u : Univalence) (E : U) (same : refl =_{Bit = Bit} s u)
  : E := ?detect
```

Compare [The HoTT Game, Working with the Circle, Part 2](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-0.html).
Where does Cubical Agda obtain the path corresponding to flip?

## 1.2.3. Transfer the test to the circle
To define a family on Circle, choose its fiber at north and say how the
fiber is identified with itself along turn. The generated recursor takes
exactly these data after the target universe. For straight wiring use
`refl`. For crossed wiring use `s u` from 1.2.2.

The proof only needs the image of off.

![Two possible wirings over one trip around the circle, drawn with the ring cut at north.](figures/1.2.3-seams.svg)

```rzk
#def wires (pBit : Bit = Bit) : Circle → U := rec-Circle U Bit pBit

#def read-loop (pBit : Bit = Bit) (p : north = north) : Bit = Bit
  := map-path Circle U (wires pBit) north north p

#def read-still (pBit : Bit = Bit) : read-loop pBit refl = refl := refl

#def read-turn (pBit : Bit = Bit) : read-loop pBit turn = pBit
  := compute-rec-Circle-turn U Bit pBit
```

Try replacing the last proof by refl. The recursor computes directly
at the point. Its action on the generating path comes with a proof.

If turn were reflexivity, what would read-loop tell us about its input path?
First derive the equality needed by detect, then finish the argument.

```rzk
#def collapse (pBit : Bit = Bit) (same : refl =_{north = north} turn)
  : refl =_{Bit = Bit} pBit
  := ?collapse

#def distinguish-turn (u : Univalence)
  (E : U) (same : refl =_{north = north} turn) : E
  := ?distinguish
```

**Optional.** Does returning to the starting wire after two turns show
that two turns equal reflexivity? Try a detector with three wires.

[Next, ask which paths preserve group operations](03-groups.rzk.md).
