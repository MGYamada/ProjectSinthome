# Project Sinthome (G***⊗***AI)

Project Sinthome is **Hilbert’s Program 2.0**, an effort to formalize Grothendieck’s *Éléments de géométrie algébrique* (EGA) and *Séminaire de géométrie algébrique* (SGA) in Lean 4 with mathlib. The source ledger records each item’s original numbering, corresponding Lean declarations, and verification status. [Source ledger](docs/ledger/EGAI-1.1-1.3.md)

## Formalization progress

The first milestone is Chapter I, §1 of the 1960 edition of EGA I. The two ledgers record the Lean declaration and verification status for each numbered item. [EGA I, 1960 edition](https://www.numdam.org/item/PMIHES_1960__4__5_0/) · [I.1.1–1.3 ledger](docs/ledger/EGAI-1.1-1.3.md) · [I.1.4–1.7 ledger](docs/ledger/EGAI-1.4-1.7.md)

| Source | Verified progress |
| --- | --- |
| **I.1.1 — Prime spectra** | The Zariski topology, basic opens, the correspondence between closed sets and radical ideals, and the spectra of quotient rings. The examples include nondiscrete rank-one valuation rings with Noetherian spectra and continuous real function rings with non-Noetherian spectra. [Prime spectrum](ProjectSinthome/EGAI/PrimeSpectrum.lean) · [Continuous functions](ProjectSinthome/EGAI/PrimeSpectrum/ContinuousFunctions.lean) · [Valuation rings](ProjectSinthome/EGAI/PrimeSpectrum/Valuation.lean) |
| **I.1.2 — Functoriality of prime spectra** | All seven numbered items are verified, including contraction, the induced residue-field maps, and the image of the spectrum of a localization. [Lean module](ProjectSinthome/EGAI/SpectrumFunctor.lean) |
| **I.1.3 — Associated module sheaves** | Basic-open sections, germs, and restrictions are identified with their canonical localization maps. The associated-sheaf functor is exact and preserves sums and intersections of subobjects. The sheaf-level tensor product and internal Hom comparisons remain open. [Associated sheaves](ProjectSinthome/EGAI/AssociatedSheaf.lean) · [Exactness](ProjectSinthome/EGAI/AssociatedSheaf/Exact.lean) · [Subobjects](ProjectSinthome/EGAI/AssociatedSheaf/Subobjects.lean) |
| **I.1.4 — Quasi-coherent modules** | The affine equivalence is available in mathlib. Localization glues across finite open covers under the hypotheses in the source ledger. The extension theorem for arbitrary quasi-compact opens remains open. [Lean module](ProjectSinthome/EGAI/OpenGluing.lean) |
| **I.1.5 — Coherent modules** | The associated sheaf of a finite module over a Noetherian ring admits a finite global presentation and is locally finitely presented. The extension theorem on arbitrary opens remains open. [Lean module](ProjectSinthome/EGAI/CoherentModules.lean) |
| **I.1.6 — Functoriality of quasi-coherent modules** | Natural comparisons identify affine direct and inverse images with restriction and extension of scalars. Affine direct image is exact on quasi-coherent modules. [Lean module](ProjectSinthome/EGAI/QuasicoherentFunctoriality.lean) |
| **I.1.7 — Morphisms of affine schemes** | All five numbered items are verified, including the characterization of affine morphisms by locality on stalks and the monomorphism of ringed spaces induced by a surjective ring map. [Lean module](ProjectSinthome/EGAI/AffineMorphisms.lean) |

On December 11, 2026, `lake build --wfail` passed. The transitive axiom audit covered 233 project declarations and 72 cited mathlib declarations. All axiom dependencies lie within `propext`, `Classical.choice`, and `Quot.sound`. [Verification record](docs/ledger/EGAI-1.1-1.3.md#検証)

## Terminology

We use mathlib’s `Scheme` for EGA I’s *préschéma* and a separated scheme for its *schéma*. Absolute separatedness is `X.IsSeparated`. For a scheme over `S`, separatedness over the base is `IsSeparated f` for the structure morphism `f : X ⟶ S`. [mathlib’s definitions of separatedness](https://leanprover-community.github.io/mathlib4_docs/Mathlib/AlgebraicGeometry/Morphisms/Separated.html)

## Build

The project uses the same dependency pins as Project Episteme. The toolchain selects Lean 4.35.0. The Lake manifest locks mathlib v4.35.0 at `56a005855ea17e0b0958f73ec801ae140b0a1679` and records the transitive package revisions. [Lean toolchain](lean-toolchain) · [Lake manifest](lake-manifest.json)

Run these commands from the repository root.

```sh
lake exe cache get
lake build --wfail
```
