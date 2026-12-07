# Borel kernels and graph colorings in Lean

This Lean development follows Ruijun Wang’s manuscripts *Borel Kernels in Borel Directed Graphs* and *A subquadratic bound for Borel coloring of digraphs of bounded out-degree*. The statements use the definitions from the OpenProblem mission proposal *Borel kernel, proper coloring and edge coloring*. [Prove2Me mission proposal](https://prove2.me/my-missions/500725ea-aefa-45cf-ba61-b83fdc9024f5)

## Main modules

| Module | Results |
| --- | --- |
| [ColorMain](BorelGraphMission/ColorMain.lean) | Subquadratic Borel vertex-color bound for finitely Borel-colorable digraphs of bounded outdegree |
| [Kernels](BorelGraphMission/Kernels.lean) | Borel quasi-kernels, domination by finitely colored sets, and the sharp domination bound |
| [Bernoulli](BorelGraphMission/Bernoulli.lean) | Kernels in the free binary Bernoulli shift under the Baire property and completed Bernoulli measurability |
| [Edge](BorelGraphMission/Edge.lean) | Sharp uniform Borel edge-color bound `max 3 (n * (k + 1))` on the forward-free part, with the full-space bound for `k ≥ 2` |
| [Literature](BorelGraphMission/Literature.lean) | Lusin–Novikov projection, bounded-degree Borel vertex coloring, and Weilacher’s integer-action edge coloring |

The Bernoulli measure obstruction uses finite permutation models. Counting bounds the number of approximate kernels. Concentration on disjoint samples of the coarse cylinder rule then contradicts the existence of an almost-everywhere kernel.

## Build

The repository pins Lean `v4.30.0` in `lean-toolchain` and Mathlib revision `c5ea00351c28e24afc9f0f84379aa41082b1188f` in the Lake configuration and manifest. Once Elan is installed, run these commands from the repository root. [Elan](https://github.com/leanprover/elan)

```sh
lake exe cache get
lake build
```

Import `BorelGraphMission` to use the library. The GitHub Actions workflow builds the repository on pushes and pull requests. [Lean workflow](.github/workflows/lean.yml)

## References and code attribution

- Ruijun Wang, *Borel Kernels in Borel Directed Graphs* and *A subquadratic bound for Borel coloring of digraphs of bounded out-degree*.
- Forte Shinko, *Lusin–Novikov via σ-ideals*. The countable-fiber decomposition adapts David Benbennick’s Lean proof. [Prove2Me proof](https://prove2.me/theorems/56a36182-ad8e-45dd-8475-a3b0c721fc6a) · [Lean adaptation](BorelGraphMission/CountableCover.lean)
- Alexander S. Kechris, Sławomir Solecki, and Stevo Todorčević, *Borel chromatic numbers*, Advances in Mathematics 141 (1999), 1–44. [Article](https://doi.org/10.1006/aima.1998.1771)
- Anton Bernshteyn, *On Baire measurable colorings of group actions*, Ergodic Theory and Dynamical Systems 41 (2021), 818–845. [Preprint](https://arxiv.org/abs/1708.09821)
- Clinton T. Conley, Steve Jackson, Andrew S. Marks, Brandon M. Seward, and Robin D. Tucker-Drob, *Borel asymptotic dimension and hyperfinite equivalence relations*, Duke Mathematical Journal 172 (2023), 3175–3226. [Article](https://doi.org/10.1215/00127094-2022-0100)
- Felix Weilacher, *Borel edge colorings for finite-dimensional groups*. [Preprint](https://arxiv.org/abs/2104.14646)
- Sven Manthe, *A formalization of Borel determinacy in Lean*. The determinacy proof is vendored from Lean Pool and ported to the pinned toolchain. [Paper](https://arxiv.org/abs/2502.03432) · [Vendor provenance](BorelGraphMission/KernelDeterminacyPool/UPSTREAM.md)

The code is distributed under the Apache License 2.0. The vendored determinacy code retains its license and copyright notices. [Repository license](LICENSE) · [Vendor license](BorelGraphMission/KernelDeterminacyPool/LICENSE)
