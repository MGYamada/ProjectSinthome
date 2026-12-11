module

public import Mathlib.Topology.Maps.Basic

public import Mathlib.Topology.ContinuousMap.Ideals
public import Mathlib.Topology.ContinuousMap.Compact

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.NoetherianSpace

/-! The continuous-function-ring example following EGA I.1.1.6. -/

public section

open Set TopologicalSpace

namespace ProjectSinthome.EGAI.PrimeSpectrum.ContinuousFunctions

variable (Y : Type*) [TopologicalSpace Y]

private def evalAt (y : Y) : C(Y, ℝ) →+* ℝ :=
  (ContinuousMap.evalAlgHom ℝ ℝ y).toRingHom

def evalPrime (y : Y) : PrimeSpectrum C(Y, ℝ) :=
  PrimeSpectrum.comap (evalAt Y y) ⟨⊥, by infer_instance⟩

/-- Evaluation gives the topology induced from the spectrum. -/
theorem evalPrime_inducing [CompactSpace Y] [T2Space Y] :
    Topology.IsInducing (evalPrime Y) := by
  rw [Topology.isInducing_iff]
  apply TopologicalSpace.ext_isClosed
  intro F
  rw [isClosed_induced_iff]
  constructor
  · intro hF
    let I : Ideal C(Y, ℝ) := ContinuousMap.idealOfSet ℝ Fᶜ
    have hset : ContinuousMap.setOfIdeal I = Fᶜ := by
      dsimp [I]
      rw [ContinuousMap.setOfIdeal_ofSet_eq_interior]
      exact (isOpen_compl_iff.mpr hF).interior_eq
    refine ⟨PrimeSpectrum.zeroLocus I, PrimeSpectrum.isClosed_zeroLocus _, ?_⟩
    ext y
    change (∀ f ∈ I, (f : C(Y, ℝ)) y = 0) ↔ y ∈ F
    have hmem : (∀ f ∈ I, (f : C(Y, ℝ)) y = 0) ↔ y ∉ ContinuousMap.setOfIdeal I :=
      (ContinuousMap.notMem_setOfIdeal).symm
    rw [hmem, hset]
    simp
  · rintro ⟨Z, hZ, hpre⟩
    obtain ⟨s, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus _).mp hZ
    have hclosed : IsClosed {y : Y | ∀ f ∈ s, (f : C(Y, ℝ)) y = 0} := by
      rw [Set.ofPred_forall]
      exact isClosed_iInter fun f => by
        by_cases hf : f ∈ s
        · simpa [hf] using (isClosed_eq f.continuous continuous_const)
        · simp [hf]
    have hpreEq : evalPrime Y ⁻¹' PrimeSpectrum.zeroLocus s =
        {y : Y | ∀ f ∈ s, (f : C(Y, ℝ)) y = 0} := by
      ext y
      change (∀ f ∈ s, (evalAt Y y) f = 0) ↔ ∀ f ∈ s, (f : C(Y, ℝ)) y = 0
      simp [evalAt]
    rw [hpre] at hpreEq
    rw [hpreEq]
    exact hclosed

/-- Evaluation at a point corresponds to the ideal of functions vanishing there. -/
theorem evalPrime_asIdeal (y : Y) :
    (evalPrime Y y).asIdeal = ContinuousMap.idealOfSet ℝ ({y}ᶜ : Set Y) := by
  ext f
  rw [ContinuousMap.mem_idealOfSet_compl_singleton]
  change (evalAt Y y f ∈ (⊥ : Ideal ℝ)) ↔ f y = 0
  simp [evalAt]

/-- The range of evaluation in the spectrum consists of all maximal ideals. -/
theorem range_evalPrime [CompactSpace Y] [T2Space Y] :
    Set.range (evalPrime Y) = {p | p.asIdeal.IsMaximal} := by
  ext p
  constructor
  · rintro ⟨y, rfl⟩
    rw [Set.mem_ofPred_eq, evalPrime_asIdeal]
    exact ContinuousMap.idealOf_compl_singleton_isMaximal ℝ y
  · intro hp
    have hmax : p.asIdeal.IsMaximal := hp

    obtain ⟨y, hy⟩ := (ContinuousMap.ideal_isMaximal_iff p.asIdeal).mp hmax
    exact ⟨y, PrimeSpectrum.ext ((evalPrime_asIdeal Y y).trans hy)⟩

/-- For an infinite compact Hausdorff space, the prime spectrum of the ring of real
continuous functions is not Noetherian. -/
theorem spec_not_noetherian [CompactSpace Y] [T2Space Y] [Infinite Y] :
    ¬ TopologicalSpace.NoetherianSpace (PrimeSpectrum C(Y, ℝ)) := by
  intro hSpec
  have hY : TopologicalSpace.NoetherianSpace Y :=
    (evalPrime_inducing Y).noetherianSpace
  exact Infinite.not_finite (α := Y) TopologicalSpace.NoetherianSpace.finite

end ProjectSinthome.EGAI.PrimeSpectrum.ContinuousFunctions
