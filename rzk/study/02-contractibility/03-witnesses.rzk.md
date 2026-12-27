# 2.3. Answers and witnesses
[Study plan](../plan.md#witnesses) · Uses [2.1](01-centers.rzk.md) and [1.2](../01-paths/02-loops.rzk.md).

Suppose a solver returns an answer x and a certificate of type P(x).
Two solvers may agree on x. Must their complete outputs agree?

```rzk
#lang rzk-1

#def Solutions (A : U) (P : A → U) : U := Σ (x : A) , P x
```

## 2.3.1. Forget the certificate
If the complete output type is contractible, extract a preferred answer.
Show that every certified answer agrees with it by projecting a path.
Do you need any assumption on P?

![Project a path of certified solutions to a path of answers.](figures/2.3.1-projection.svg)

```rzk
#def answer (A : U) (P : A → U) (C : Contractible (Solutions A P))
  : A := ?answer

#def answer-agrees (A : U) (P : A → U) (C : Contractible (Solutions A P))
  (x : A) (w : P x) : answer A P C = x := ?answerAgrees
```

## 2.3.2. Tag the same answer twice
Try the converse. Give each answer a choice of two labels, off and on.
Take A contractible, for example Trip Circle north. First show that any
two tagged outputs agree on the answer. Then compare two outputs with
the very same answer a. Unlike 2.1.3 the second projection now has a
fixed codomain.

![Both outputs project to a, but their labels differ. An equality of outputs would identify off and on.](figures/2.3.2-tags.svg)

```rzk
#def Tagged (A : U) : U := Solutions A (\ x → Bit)

#def same-answer (A : U) (C : Contractible A) (u v : Tagged A)
  : first u = first v := ?sameAnswer

#def compare-tags (A : U) (a : A) (C : Contractible (Tagged A))
  : off = on := ?compareTags
```

## 2.3.3. Refute the converse
Return to the [two tags in 2.3.2](#232-tag-the-same-answer-twice).
Combine compare-tags with separate from 1.2. As before, deriving any
requested E expresses contradiction. Why does this step only need an
inhabitant of A? Instantiate it with the stationary trip on the circle.

```rzk
#def tags-not-contractible (A : U) (a : A) (E : U)
  (C : Contractible (Tagged A)) : E := ?tagsImpossible

#def tagged-trips (E : U) (C : Contractible (Tagged (Trip Circle north)))
  : E := ?taggedTrips
```

**Looking ahead.** For two consecutive arrows, an answer will be a
candidate composite and its witness a filled triangle. The Segal condition
in chapter 4 asks for contractibility of the complete output. Section 2.3.1
then compares the composites. First we need a way to describe the triangles.

[Start with a directed square in 3.1](../03-shapes/01-square.rzk.md).
