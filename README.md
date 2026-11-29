# Return of the Ring: the Lean 4 proof of Theorem 1.1

[![Build](https://github.com/BartlettCJ/return-of-the-ring-lean/actions/workflows/build.yml/badge.svg)](https://github.com/BartlettCJ/return-of-the-ring-lean/actions/workflows/build.yml)

This repository is the formal proof that accompanies the paper

> Chris Bartlett, *Return of the Ring: Whole-Number Certificates for Every Endpoint Total*, working paper,
> version 1.01, 11 November 2026. DOI [10.5281/zenodo.24121981](https://doi.org/10.5281/zenodo.24121981).
> Paper page, with Japanese and Simplified Chinese translations:
> [bartlettcj.github.io/papers/return-of-the-ring](https://bartlettcj.github.io/papers/return-of-the-ring/).

The paper settles the implication left open in its companion,
*One Ring to Host It All* (DOI [10.5281/zenodo.23755207](https://doi.org/10.5281/zenodo.23755207)): if the
certificate inequalities of that paper can be satisfied by real numbers, they can be satisfied by whole numbers.
This repository proves that implication in Lean 4, for demands and inventories in the natural numbers, which
covers every case of *One Ring to Host It All*.

## The main theorem

```lean
theorem OneRing.GeneralAggregate.real_iff_numeric
    {V : Type} [Fintype V] [DecidableEq V] (f : V → V) (T : ℕ) (a m : V → ℕ) :
    (∃ g h, OneRing.RealNumericCertificate f T a m g h) ↔
      ∃ g h, OneRing.NumericCertificate f T a m g h
```

For every finite type `V`, every map `f : V → V`, every horizon `T` and all `a, m : V → ℕ`, real vectors `g, h`
forming a real certificate exist if and only if natural-number vectors `g, h` forming a certificate exist.
`RealNumericCertificate` (in `OneRing/PureCycleAggregate.lean`) and `NumericCertificate`
(in `OneRing/Certificate.lean`) are the four families of inequalities over the reals and over the natural numbers.

The corollary `OneRing.GeneralAggregate.real_hasHost` turns a real certificate with a positive total inventory
into a host: a single circular word with the required inventory and good starts.

`Check.lean` prints the statement and the axioms each result depends on. All three results it checks depend
only on Lean's standard axioms, `propext`, `Classical.choice` and `Quot.sound`. No file contains `sorry`.

## Contents

| Path | What it is |
|---|---|
| `OneRing/` | 38 Lean files: the five written for this theorem and every file they depend on |
| `Check.lean` | prints the statement and the axioms it depends on |
| `lean-toolchain` | the Lean version, 4.19.0 |
| `lakefile.lean` | the project description; it names mathlib at one fixed commit |
| `lake-manifest.json` | the fixed commits of mathlib and of the eight libraries mathlib uses |
| `recorded_build.txt` | what `Check.lean` printed in the build recorded for the paper |

The five files written for this theorem, in the order they build on each other:

| File | What it proves |
|---|---|
| `OneRing/GeneralAggregateRounding.lean` | an integer solution from a real one whose excess is strictly below one |
| `OneRing/GeneralAggregateRouting.lean` | unit routes along the cycle |
| `OneRing/GeneralAggregateGate.lean` | the network with the selected endpoint arcs rerouted through one gate |
| `OneRing/GeneralAggregateUnit.lean` | a real core with selected endpoint mass one gives a natural core with mass at least one |
| `OneRing/GeneralAggregate.lean` | the connected lemma, `real_iff_numeric` and the host corollary |

In the comments of these files the statement is called "Theorem A"; it is Theorem 1.1 of the paper. The other
files formalise the parts of *One Ring to Host It All* (version 1.32) that the proof uses: the certificate and
host definitions, the decomposition into components, integrality of bounded flows, the cases already proved in
that paper, and the construction of a host from an integer certificate. References in their comments such as
"v1.32 Theorem 2.1" are to that paper.

The files are exactly the `lean/` folder of the archive on the paper's Zenodo record, apart from this README,
which replaces the archive's `README.txt`.

## Building

Install [elan](https://lean-lang.org), the Lean version manager. Then, in this folder:

```sh
lake exe cache get
lake build
```

The first command fetches mathlib at the fixed commit, with its compiled files; this is a download of several
gigabytes. The second compiles the 38 files and `Check.lean`, which prints the statement and, for each of the
three results, the line `depends on axioms: [propext, Classical.choice, Quot.sound]`.

The build recorded for the paper used Lean 4.19.0 and mathlib at commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`. The badge at the top shows the same build run by GitHub on every
change to this repository.

## How the proof goes

The proof does not follow Section 4 of the paper. It normalises the selected endpoint mass to one, reroutes the
selected endpoint arcs through a common gate, shows that the rerouting raises each cycle capacity row by less than
one, and applies an integer-optimum theorem for bounded flows. Nothing else in the paper is formalised: its
further results, on the totals of endpoint counts and the examples that mark their limits, are proved in the
paper itself.

## Licence and citation

The Lean files are released under the MIT License (see `LICENSE`). To cite this work, please cite the paper by its
DOI, [10.5281/zenodo.24121981](https://doi.org/10.5281/zenodo.24121981); `CITATION.cff` gives the details.
