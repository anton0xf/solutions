# Rzk study plan
The goal of this course is to explore the type theory underlying Rzk and learn how to use it to develop synthetic category theory.

We begin with identity types and paths, explore contractibility and its relationship to uniqueness, and then introduce directed shapes and extension types.

Along the way, we will investigate how familiar categorical structures arise from the geometry of types. Why do functions automatically preserve composition? Why is naturality automatic? What makes these properties consequences of the theory itself?

## Start here
Work through [1. Paths](#paths) → [2. Contractibility](#centers) →
[3. Shapes](#square). Chapter 2 explains what uniqueness means when
a solution includes a witness. In chapter 3 we build the triangles
that will serve as witnesses for composition.

Each chapter with exercises has its own folder.
For example, exercise 1.4.2 is in `01-paths/04-swap.rzk.md`.
The [project file](rzk.yaml) loads these
worksheets in study order independently of the parent project.

From the repository root, with Rzk 0.11.6 on PATH, run

```sh
cd rzk/study
rzk typecheck --allow-holes
```

Expect 52 named goals initially (29 in chapter 1, 15 in chapter 2 and eight in chapter 3).
Replace one hole at a time and rerun the check.
Once all goals are gone, run `rzk typecheck` without the flag.
Expect `Everything is ok!`. A strict check rejects unfinished worksheets.

## Route through the theory
Chapters 4–6 are reading and project ideas for now.

Try stating each result in Rzk before looking at the linked sHoTT proofs.

<a id="chapter-1"></a>

### 1. Paths and transport
**Reading.** In the [HoTT Book](https://homotopytypetheory.org/book/), use §§2.1–2.4 for path operations and transport,
§§2.10 and 4.3 for univalence and bi-invertibility, §6.4 for the circle,
and §§2.7 and 2.14 for dependent pairs and equality of structures.

[Browse 01-paths](01-paths/)

<a id="paths"></a>

**[1.1. What can a path do?](01-paths/01-paths.rzk.md)**

- [1.1.1 Read path induction](01-paths/01-paths.rzk.md#111-read-path-induction)
- [1.1.2 Predict which side computes](01-paths/01-paths.rzk.md#112-predict-which-side-computes)
- [1.1.3 Carry a value](01-paths/01-paths.rzk.md#113-carry-a-value)

<a id="loops"></a>

**[1.2. Detect a loop with a switch](01-paths/02-loops.rzk.md)**

**Before 1.2.** Draw a loop in [Unwinding Spaces](https://theaxiomacademy.org/learn/algtop-intro-unwinding-spaces).
The lift to the helix records the number of turns. What survives if you
keep only the parity of the endpoint? For the definition, examples and
path lifting, see [Panov, lecture 16](https://teach-in.ru/lecture/2022-04-11-Panov) at 52:48, 57:54 and 1:16:40 (Russian).

- [1.2.1 Distinguish the wire labels](01-paths/02-loops.rzk.md#121-distinguish-the-wire-labels)
- [1.2.2 Detect a nontrivial path in the universe](01-paths/02-loops.rzk.md#122-detect-a-nontrivial-path-in-the-universe) — derive the switch path and its action from univalence.
- [1.2.3 Transfer the test to the circle](01-paths/02-loops.rzk.md#123-transfer-the-test-to-the-circle)

**After 1.2.** Compare [The HoTT Game · Working with the Circle](https://thehottgameguide.readthedocs.io/en/latest/1-fundamental-group/quest-0.html),
Parts 1–2. Find the counterparts of `flip-equiv`, `s` and `moves`.
Which proof in Rzk needs the explicit univalence parameter? See the
[parallel HoTT study plan](../../math/hom/study-plan.md) for the Agda route.

<a id="groups"></a>

**[1.3. Paths and group isomorphisms](01-paths/03-groups.rzk.md)**

- [1.3.1 Read the structure](01-paths/03-groups.rzk.md#131-read-the-structure)
- [1.3.2 Package an isomorphism](01-paths/03-groups.rzk.md#132-package-an-isomorphism)
- [1.3.3 Read an isomorphism from a path](01-paths/03-groups.rzk.md#133-read-an-isomorphism-from-a-path)

<a id="swap"></a>

**[1.4. A loop of groups](01-paths/04-swap.rzk.md)**

- [1.4.1 Exchange the factors](01-paths/04-swap.rzk.md#141-exchange-the-factors)
- [1.4.2 Build the automorphism](01-paths/04-swap.rzk.md#142-build-the-automorphism)
- [1.4.3 Turn the symmetry into a loop](01-paths/04-swap.rzk.md#143-turn-the-symmetry-into-a-loop)
- [1.4.4 Detect the loop](01-paths/04-swap.rzk.md#144-detect-the-loop)

**Further practice.** After 1.1, revisit concatenation by path induction. Change which path
you eliminate first. Which unit law now holds by computation? Prove both
unit laws and associativity. Define the action of a function on paths
and transport in a family. Derive naturality of a homotopy.

<a id="chapter-2"></a>

### 2. Contractibility
**Reading.** In the [HoTT Book](https://homotopytypetheory.org/book/), compare mere propositions (§3.3) with
contractible types (§3.11). For the connection to equivalences, see
half adjoint equivalences (§4.2) and contractible fibers (§4.4).

[Browse 02-contractibility](02-contractibility/)

<a id="centers"></a>

**[2.1. Centers of contraction](02-contractibility/01-centers.rzk.md)**

- [2.1.1 Connect two solutions](02-contractibility/01-centers.rzk.md#211-connect-two-solutions)
- [2.1.2 Let the endpoint vary](02-contractibility/01-centers.rzk.md#212-let-the-endpoint-vary)
- [2.1.3 Revisit the circle](02-contractibility/01-centers.rzk.md#213-revisit-the-circle)

<a id="path-spaces"></a>

**[2.2. Paths in a contractible type](02-contractibility/02-paths.rzk.md)**

- [2.2.1 Cancel a detour](02-contractibility/02-paths.rzk.md#221-cancel-a-detour)
- [2.2.2 Compare the chosen route with any path](02-contractibility/02-paths.rzk.md#222-compare-the-chosen-route-with-any-path)
- [2.2.3 Compare two arbitrary paths](02-contractibility/02-paths.rzk.md#223-compare-two-arbitrary-paths)

<a id="witnesses"></a>

**[2.3. Answers and witnesses](02-contractibility/03-witnesses.rzk.md)**

- [2.3.1 Forget the certificate](02-contractibility/03-witnesses.rzk.md#231-forget-the-certificate)
- [2.3.2 Tag the same answer twice](02-contractibility/03-witnesses.rzk.md#232-tag-the-same-answer-twice)
- [2.3.3 Refute the converse](02-contractibility/03-witnesses.rzk.md#233-refute-the-converse)

<a id="chapter-3"></a>

### 3. Shapes and extension types
**Reading.** [Riehl and Shulman, *A type theory for synthetic ∞-categories*](https://arxiv.org/abs/1705.07442), §§2–3.

**Formalization.** [sHoTT · Shapes and extension types](https://rzk-lang.github.io/sHoTT/simplicial-hott/02-simplicial-type-theory.rzk/)

[Browse 03-shapes](03-shapes/)

<a id="square"></a>

**[3.1. Read a square](03-shapes/01-square.rzk.md)**

- [3.1.1 Complete both routes](03-shapes/01-square.rzk.md#311-complete-both-routes)
- [3.1.2 Find a common diagonal](03-shapes/01-square.rzk.md#312-find-a-common-diagonal)

<a id="cut"></a>

**[3.2. Cut along the diagonal](03-shapes/02-cut.rzk.md)**

- [3.2.1 The lower triangle](03-shapes/02-cut.rzk.md#321-the-lower-triangle)
- [3.2.2 The upper triangle](03-shapes/02-cut.rzk.md#322-the-upper-triangle)

<a id="glue"></a>

**[3.3. Glue two triangles](03-shapes/03-glue.rzk.md)**

- [3.3.1 Check the overlap](03-shapes/03-glue.rzk.md#331-check-the-overlap)
- [3.3.2 Cover the square](03-shapes/03-glue.rzk.md#332-cover-the-square)

**Further practice.** After 3.3, transpose a square twice. Construct both degenerate
triangles from a single arrow. Describe a tetrahedron by coordinate
inequalities, then omit one face at a time to obtain its four horns.

### 4. Segal types
**Reading.** [Riehl and Shulman, *A type theory for synthetic ∞-categories*](https://arxiv.org/abs/1705.07442), §5.

**Formalization.** [sHoTT · Segal types](https://rzk-lang.github.io/sHoTT/simplicial-hott/05-segal-types.rzk/)

Fix two consecutive arrows. Let the third edge and the triangle filling
vary together. Assuming this type of pairs is contractible, extract a
composite and compare it with any candidate. Apply this twice to the
cut square to equate the two composites. Derive the unit laws from the
degenerate triangles, then tackle associativity. Compare with an ordinary
category when all hom-types are sets.

### 5. Functors and transformations
**Reading.** [Riehl and Shulman, *A type theory for synthetic ∞-categories*](https://arxiv.org/abs/1705.07442), §6.

**Formalization.** [sHoTT · Functors and transformations](https://rzk-lang.github.io/sHoTT/simplicial-hott/06-2cat-of-segal-types.rzk/)

Map arrows and triangles along a function. Prove preservation of identities
and composition, tracking which steps need the Segal condition. Given an
arrow α from F to G in the function type and an arrow f in the domain,
inspect the square (t, s) ↦ α(s)(f(t)). Identify its edges and apply **4**.

### 6. Families and Yoneda
**Reading.** [Riehl and Shulman, *A type theory for synthetic ∞-categories*](https://arxiv.org/abs/1705.07442), §§7–9.

**Formalization.** [sHoTT · Families and Yoneda](https://rzk-lang.github.io/sHoTT/simplicial-hott/08-covariant.rzk/)

Fix the starting point of a lift to get covariant action. Fix its endpoint
to get contravariant action. Show that Hom(−, a) has the latter structure.
For a fiberwise map, compare the image of a lift with the chosen lift
in the target family (Riehl and Shulman, Proposition 8.17). Resume Yoneda Game, prove
the lemma and derive full faithfulness of the Yoneda embedding.

## Further reading
- [Could ∞-Category Theory Be Taught to Undergraduates?](https://emilyriehl.github.io/files/undergraduates.pdf) for geometric motivation.
- [Rzk: a Proof Assistant for Synthetic ∞-Categories](https://arxiv.org/abs/2607.12207) for how Rzk checks shapes and terms.
