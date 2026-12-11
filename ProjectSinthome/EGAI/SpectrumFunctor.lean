module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal

universe u v

public section

namespace ProjectSinthome.EGAI.PrimeSpectrum

open Topology

variable {A : Type u} {A' : Type v}
variable [CommRing A] [CommRing A']

/-- EGA I.1.2.1 (1960): the residue-field map at a prime under contraction. -/
noncomputable def residueFieldMap (φ : A' →+* A) (x : PrimeSpectrum A) :
    (PrimeSpectrum.comap φ x).asIdeal.ResidueField →+* x.asIdeal.ResidueField :=
  Ideal.ResidueField.map (PrimeSpectrum.comap φ x).asIdeal x.asIdeal φ rfl

/-- EGA I.1.2.1.1: the residue-field map commutes with evaluation. -/
theorem residueFieldMap_algebraMap (φ : A' →+* A) (x : PrimeSpectrum A) (f : A') :
    residueFieldMap φ x (algebraMap A' (PrimeSpectrum.comap φ x).asIdeal.ResidueField f) =
      algebraMap A x.asIdeal.ResidueField (φ f) := by
  exact Ideal.ResidueField.map_algebraMap _ _ φ rfl f

/-- EGA I.1.2.2.2: the inverse image of the principal open `D(f)`. -/
theorem preimage_basicOpen (φ : A' →+* A) (f : A') :
    PrimeSpectrum.comap φ ⁻¹' PrimeSpectrum.basicOpen f = PrimeSpectrum.basicOpen (φ f) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen,
    PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]

/-- EGA I.1.2.4: lifting every ring element up to a unit gives an embedding of spectra. -/
theorem isEmbedding_comap_of_unit_mul (φ : A' →+* A)
    (h : ∀ a : A, ∃ (b : A') (u : Aˣ), a = (u : A) * φ b) :
    IsEmbedding (PrimeSpectrum.comap φ) := by
  apply IsInducing.isEmbedding
  constructor
  apply TopologicalSpace.ext_isClosed
  intro s
  rw [isClosed_induced_iff]
  constructor
  · intro hs
    obtain ⟨E, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
    let E' : Set A' := {b | ∃ a ∈ E, ∃ u : Aˣ, a = (u : A) * φ b}
    refine ⟨PrimeSpectrum.zeroLocus E', PrimeSpectrum.isClosed_zeroLocus E', ?_⟩
    rw [PrimeSpectrum.preimage_comap_zeroLocus]
    ext p
    simp only [PrimeSpectrum.mem_zeroLocus]
    constructor
    · intro hp a ha
      obtain ⟨b, u, rfl⟩ := h a
      exact (p.asIdeal.unit_mul_mem_iff_mem u.isUnit).2 (hp ⟨b, ⟨_, ha, u, rfl⟩, rfl⟩)
    · intro hp y hy
      obtain ⟨b, ⟨a, ha, u, rfl⟩, rfl⟩ := hy
      exact (p.asIdeal.unit_mul_mem_iff_mem u.isUnit).1 (hp ha)
  · rintro ⟨t, ht, rfl⟩
    exact ht.preimage (PrimeSpectrum.continuous_comap φ)

/-- EGA I.1.2.6: the spectrum of a localization identifies with the primes disjoint
from the denominator submonoid. -/
noncomputable def localizationHomeomorph (S : Type*) [CommRing S]
    [Algebra A S] (M : Submonoid A) [IsLocalization M S] :
    PrimeSpectrum S ≃ₜ {p : PrimeSpectrum A | Disjoint (M : Set A) p.asIdeal} :=
  (PrimeSpectrum.localization_comap_isEmbedding S M).toHomeomorph.trans <|
    Homeomorph.setCongr (PrimeSpectrum.localization_comap_range S M)

end ProjectSinthome.EGAI.PrimeSpectrum
