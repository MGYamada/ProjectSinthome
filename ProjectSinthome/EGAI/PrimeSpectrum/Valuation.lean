module

public import Mathlib.RingTheory.Valuation.Archimedean
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Topology.NoetherianSpace

/-! The nondiscrete valuation ring example following EGA I.1.1.6. -/

public section

namespace ProjectSinthome.EGAI.PrimeSpectrum.Valuation

variable {K Γ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ]
variable (v : Valuation K Γ)

/-- A densely ordered value image makes the valuation ring non-Noetherian.
The Archimedean hypothesis on the image is the value-group formulation of rank one. -/
theorem valuationSubring_not_noetherian
    [MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))]
    (hdense : DenselyOrdered (MonoidHom.mrange (v : K →*₀ Γ))) :
    ¬ IsNoetherianRing v.valuationSubring := by
  intro hN
  have : IsNoetherianRing v.valuationSubring := hN
  have hv : v.Integers v.valuationSubring := Valuation.valuationSubring.integers v
  have : IsDomain v.valuationSubring := hv.hom_inj.isDomain
  have : ValuationRing v.valuationSubring := ValuationRing.of_integers v hv
  have : IsBezout v.valuationSubring := inferInstance
  have : IsPrincipalIdealRing v.valuationSubring := inferInstance
  have hnot : ¬ DenselyOrdered (MonoidHom.mrange (v : K →*₀ Γ)) :=
    (@Valuation.Integers.isPrincipalIdealRing_iff_not_denselyOrdered_mrange
      K Γ v.valuationSubring _ _ _ _ v ‹MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))› hv).1
      (inferInstance : IsPrincipalIdealRing v.valuationSubring)
  exact hnot hdense

/-- In an Archimedean valued field, every nonzero prime of the valuation ring
is its maximal ideal. -/
theorem prime_eq_maximal_of_ne_bot
    [MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))]
    {P : Ideal v.valuationSubring} [P.IsPrime] (hP : P ≠ ⊥) :
    P = IsLocalRing.maximalIdeal v.valuationSubring := by
  let A := v.valuationSubring
  let ⟨x, hxP, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  have hvA : v.Integers A := Valuation.valuationSubring.integers v
  have hle : IsLocalRing.maximalIdeal A ≤ P := by
    intro y hy
    have hylt : v (y : K) < 1 := (Valuation.mem_maximalIdeal_iff K v).mp hy
    let a : MonoidHom.mrange (v : K →*₀ Γ) := ⟨v (y : K), ⟨(y : K), rfl⟩⟩
    let bx : MonoidHom.mrange (v : K →*₀ Γ) := ⟨v (x : K), ⟨(x : K), rfl⟩⟩
    have hbx0 : bx ≠ 0 := by
      intro h
      have hvx : v (x : K) = 0 := by simpa [bx] using congrArg Subtype.val h
      exact hxne (Subtype.ext (v.zero_iff.mp hvx))
    have ha : a < 1 := by exact Subtype.coe_lt_coe.mpr hylt
    obtain ⟨n, hn⟩ := exists_pow_lt₀ (a := a) ha (Units.mk0 bx hbx0)
    have hval : v ((y : K) ^ n) ≤ v (x : K) := by
      rw [map_pow]
      have hn' : v (y : K) ^ n < v (x : K) := by
        change (a : Γ) ^ n < (bx : Γ) at hn
        simpa [a, bx] using hn
      exact le_of_lt hn'
    have hdvd : x ∣ y ^ n := hvA.dvd_iff_le.mpr hval
    have hpow : y ^ n ∈ P := Ideal.mem_of_dvd P hdvd hxP
    exact Ideal.IsPrime.mem_of_pow_mem (inferInstance : P.IsPrime) n hpow
  exact ((inferInstance : (IsLocalRing.maximalIdeal A).IsMaximal).eq_of_le
    (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)) hle).symm

/-- A nondiscrete rank-one valuation ring has exactly one nonzero prime. -/
theorem existsUnique_nonzero_prime
    [MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))]
    [DenselyOrdered (MonoidHom.mrange (v : K →*₀ Γ))] :
    ∃! P : Ideal v.valuationSubring, P.IsPrime ∧ P ≠ ⊥ := by
  let M : Ideal v.valuationSubring := IsLocalRing.maximalIdeal v.valuationSubring
  have hM : M.IsPrime := inferInstance
  have hM0 : M ≠ ⊥ := by
    obtain ⟨g, hg0, hg1⟩ := exists_between (zero_lt_one : (0 : MonoidHom.mrange (v : K →*₀ Γ)) < 1)
    obtain ⟨x, hx⟩ := MonoidHom.mem_mrange.mp g.2
    have hxΓ : v x = (g : Γ) := hx
    have hxlt : v x < 1 := by rw [hxΓ]; exact Subtype.coe_lt_coe.mp hg1
    let y : v.valuationSubring := ⟨x, hxlt.le⟩
    intro hbot
    have hyM : y ∈ M := (Valuation.mem_maximalIdeal_iff K v).2 hxlt
    have hy0 : y ≠ 0 := by
      intro hy
      have hxzero : x = 0 := congrArg Subtype.val hy
      have hgz : (g : Γ) = 0 := hxΓ.symm.trans (by rw [hxzero, map_zero])
      exact (ne_of_gt hg0) (Subtype.ext hgz)
    have hyzero : y = 0 := by simpa [hbot] using hyM
    exact hy0 hyzero
  refine ⟨M, ⟨hM, hM0⟩, ?_⟩
  rintro P ⟨hP, hP0⟩
  have : P.IsPrime := hP
  exact prime_eq_maximal_of_ne_bot v hP0

/-- The spectrum of a rank-one valuation ring has at most two points. -/
theorem valuationRing_primeSpectrum_finite
    [MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))] :
    Finite (PrimeSpectrum v.valuationSubring) := by
  apply Finite.of_injective (fun p : PrimeSpectrum v.valuationSubring => decide (p.asIdeal ≠ ⊥))
  intro p q hpq
  apply PrimeSpectrum.ext
  by_cases hp : p.asIdeal = ⊥ <;> by_cases hq : q.asIdeal = ⊥
  · exact hp.trans hq.symm
  · simp [hp, hq] at hpq
  · simp [hp, hq] at hpq
  · exact (prime_eq_maximal_of_ne_bot v hp).trans (prime_eq_maximal_of_ne_bot v hq).symm

theorem valuationRing_primeSpectrum_noetherian
    [MulArchimedean (MonoidHom.mrange (v : K →*₀ Γ))] :
    TopologicalSpace.NoetherianSpace (PrimeSpectrum v.valuationSubring) := by
  have : Finite (PrimeSpectrum v.valuationSubring) := valuationRing_primeSpectrum_finite v
  infer_instance

end ProjectSinthome.EGAI.PrimeSpectrum.Valuation
