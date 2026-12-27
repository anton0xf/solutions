# Rzk study plan
After Warmup, pause Yoneda at *Naturality is automatic*. Why should a map
between fibers respect the action of arrows when its type mentions no such
law? Build up to this question by comparing the two routes around a square.

## Start here
Work through the files in order. Each uses definitions from the previous
ones. The local [project file](rzk.yaml) keeps unfinished exercises out
of the parent project.

**Equality paths first** · HoTT §§2.1–2.3 and 6.4

- [A. What can a path do?](00a-paths.rzk.md) — reverse and join paths, compare unit laws and undo transport.
- [B. Detect a loop with a switch](00b-loops.rzk.md) — distinguish a circle loop from reflexivity given a path of types that moves a label. The switch is an explicit hypothesis.

**Directed edges next** · Compare reversal in A with the orientation of an edge.

1. [Read a square](01-square.rzk.md) — recover two routes and a diagonal.
2. [Cut the square](02-cut.rzk.md) — relate each route to that diagonal.
3. [Glue the triangles](03-glue.rzk.md) — check what makes the pieces agree.

From the repository root, with Rzk 0.11.6 on PATH, run

```sh
cd rzk/study
rzk typecheck --allow-holes
```

Expect 17 named goals initially (nine on paths and eight on squares). Replace one hole at a time and rerun
the check. Once all goals are gone, run `rzk typecheck` without the flag.
Expect `Everything is ok!`. A strict check rejects unfinished worksheets.

## Route through the theory
Start with A and B in **1**, then work through the squares in **3**.
Return to **2** before extracting composition in **4** and continue through
**5–6**. The five worksheets above cover the opening part of this route.

For **1–2**, use the [HoTT Book](https://homotopytypetheory.org/book/).
For **3–6**, section numbers refer to [Riehl and Shulman](https://arxiv.org/abs/1705.07442).
Try stating each result in Rzk before looking at the linked sHoTT proofs.

### 1. Paths and transport · HoTT §§2.1–2.4
After A and B, revisit concatenation by path induction. Change which path
you eliminate first. Which unit law now holds by computation? Prove both
unit laws and associativity. Define the action of a function on paths
and transport in a family. Derive naturality of a homotopy.

### 2. Contractibility · HoTT §§3.3, 3.11 and 4.2
Contract the type of pairs (y, p) with p a path from a fixed x to y.
Prove that paths between any two points of a contractible type form a
contractible type. Compare uniqueness of a candidate with contractibility
of the pair consisting of the candidate and its witness.

### 3. [Shapes and extension types](https://rzk-lang.github.io/sHoTT/simplicial-hott/02-simplicial-type-theory.rzk/) · §§2–3
After the worksheets, transpose a square twice. Construct both degenerate
triangles from a single arrow. Describe a tetrahedron by coordinate
inequalities, then omit one face at a time to obtain its four horns.

### 4. [Segal types](https://rzk-lang.github.io/sHoTT/simplicial-hott/05-segal-types.rzk/) · §5
Fix two consecutive arrows. Let the third edge and the triangle filling
vary together. Assuming this type of pairs is contractible, extract a
composite and compare it with any candidate. Apply this twice to the
cut square to equate the two composites. Derive the unit laws from the
degenerate triangles, then tackle associativity. Compare with an ordinary
category when all hom-types are sets.

### 5. [Functors and transformations](https://rzk-lang.github.io/sHoTT/simplicial-hott/06-2cat-of-segal-types.rzk/) · §6
Map arrows and triangles along a function. Prove preservation of identities
and composition, tracking which steps need the Segal condition. Given an
arrow α from F to G in the function type and an arrow f in the domain,
inspect the square (t, s) ↦ α(s)(f(t)). Identify its edges and apply **4**.

### 6. [Families and Yoneda](https://rzk-lang.github.io/sHoTT/simplicial-hott/08-covariant.rzk/) · §§7–9
Fix the starting point of a lift to get covariant action. Fix its endpoint
to get contravariant action. Show that Hom(−, a) has the latter structure.
For a fiberwise map, compare the image of a lift with the chosen lift
in the target family (§8, Proposition 8.17). Resume Yoneda Game, prove
the lemma and derive full faithfulness of the Yoneda embedding.

## Further reading
- [Could ∞-Category Theory Be Taught to Undergraduates?](https://emilyriehl.github.io/files/undergraduates.pdf) for geometric motivation.
- [Rzk: a Proof Assistant for Synthetic ∞-Categories](https://arxiv.org/abs/2607.12207) for how Rzk checks shapes and terms.
