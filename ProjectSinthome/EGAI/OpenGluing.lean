module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-! Finite-cover arguments for EGA I (1960), I.1.4.1.1. -/

public section

open CategoryTheory TopologicalSpace Opposite

namespace ProjectSinthome.EGAI.OpenGluing

universe u

variable {R : Type u} [CommRing R] {X : TopCat.{u}}

/-- The annihilating exponents on a finite open cover can be replaced by one exponent. -/
theorem finiteOpenCover_pow_smul_eq_zero (P : TopCat.Sheaf (ModuleCat.{u} R) X)
    {ι : Type u} [Finite ι] {V : Opens X} (U : ι → Opens X)
    (hU : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i) (f : R) (t : P.obj.obj (op V))
    (hlocal : ∀ i, ∃ n : ℕ, f ^ n • P.obj.map (homOfLE (hU i)).op t = 0) :
    ∃ N : ℕ, f ^ N • t = 0 := by
  classical
  let _ := Fintype.ofFinite ι
  choose n hn using hlocal
  let N : ℕ := Finset.univ.sup n
  refine ⟨N, P.eq_of_locally_eq' U V (fun i => homOfLE (hU i)) hcover (f ^ N • t) 0 ?_⟩
  intro i
  have hle : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
  have hdecomp : N = (N - n i) + n i := (Nat.sub_add_cancel hle).symm
  erw [map_smul, hdecomp, pow_add, mul_smul, hn i, smul_zero, map_zero]

variable (P : TopCat.Sheaf (ModuleCat.{u} R) X)

/-- The underlying type of sections over an open. -/
private abbrev Section (U : Opens X) := P.obj.obj (op U)

/-- Restriction of a section along an inclusion of opens. -/
private def restrict {U V : Opens X} (h : U ≤ V) : Section P V → Section P U :=
  ((P.obj.map (homOfLE h).op).hom)

@[simp]
private theorem restrict_comp {A B C : Opens X} (hAB : A ≤ B) (hBC : B ≤ C)
    (s : Section P C) :
    restrict P hAB (restrict P hBC s) = restrict P (hAB.trans hBC) s := by
  dsimp [restrict]
  rw [← P.obj.map_comp_apply, ← op_comp, homOfLE_comp]

@[simp]
private theorem restrict_smul {U V : Opens X} (h : U ≤ V) (r : R) (s : Section P V) :
    restrict P h (r • s) = r • restrict P h s := by
  simp [restrict]

/-- If each member of a finite open cover has a lift of a power of a section on W,
and sections that agree on W become equal after multiplying by some power on every
overlap, then a common power of the section lifts to V. -/
theorem finiteOpenCover_exists_pow_smul_lift
    {ι : Type u} [Finite ι]
    (V W : Opens X) (hWV : W ≤ V) (U : ι → Opens X)
    (hUiV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (f : R) (s : P.obj.obj (op W))
    (hlocal : ∀ i, ∃ n : ℕ, ∃ t : P.obj.obj (op (U i)),
      P.obj.map (homOfLE (inf_le_left : U i ⊓ W ≤ U i)).op t =
        f ^ n • P.obj.map (homOfLE (inf_le_right : U i ⊓ W ≤ W)).op s)
    (hoverlap : ∀ i j (z : P.obj.obj (op (U i ⊓ U j))),
      P.obj.map (homOfLE (inf_le_left : (U i ⊓ U j) ⊓ W ≤ U i ⊓ U j)).op z = 0 →
      ∃ n : ℕ, f ^ n • z = 0) :
    ∃ N : ℕ, ∃ t : P.obj.obj (op V),
      P.obj.map (homOfLE hWV).op t = f ^ N • s := by
  classical
  let _ := Fintype.ofFinite ι
  choose n t ht using hlocal
  let L : ℕ := Finset.univ.sup n
  have hnL (i : ι) : n i ≤ L := Finset.le_sup (Finset.mem_univ i)
  let tL (i : ι) : Section P (U i) := f ^ (L - n i) • t i
  have htL (i : ι) :
      restrict P (inf_le_left : U i ⊓ W ≤ U i) (tL i) =
        f ^ L • restrict P (inf_le_right : U i ⊓ W ≤ W) s := by
    have hi : restrict P (inf_le_left : U i ⊓ W ≤ U i) (t i) =
        f ^ n i • restrict P (inf_le_right : U i ⊓ W ≤ W) s := ht i
    rw [restrict_smul, hi, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hnL i)]
  have hdiff (i j : ι) : ∃ m : ℕ,
      f ^ m • (restrict P (inf_le_left : U i ⊓ U j ≤ U i) (tL i) -
        restrict P (inf_le_right : U i ⊓ U j ≤ U j) (tL j)) = 0 := by
    let O := U i ⊓ U j
    let z : Section P O :=
      restrict P (inf_le_left : O ≤ U i) (tL i) -
        restrict P (inf_le_right : O ≤ U j) (tL j)
    have hOwi : O ⊓ W ≤ U i ⊓ W := by
      apply le_inf
      · exact (inf_le_left : O ⊓ W ≤ O).trans (inf_le_left : O ≤ U i)
      · exact (inf_le_right : O ⊓ W ≤ W)
    have hOwj : O ⊓ W ≤ U j ⊓ W := by
      apply le_inf
      · exact (inf_le_left : O ⊓ W ≤ O).trans (inf_le_right : O ≤ U j)
      · exact (inf_le_right : O ⊓ W ≤ W)
    have hi : restrict P ((inf_le_left : O ⊓ W ≤ O).trans (inf_le_left : O ≤ U i)) (tL i) =
        f ^ L • restrict P (inf_le_right : O ⊓ W ≤ W) s := by
      calc
        _ = restrict P hOwi (restrict P (inf_le_left : U i ⊓ W ≤ U i) (tL i)) := by
          rw [restrict_comp]
        _ = restrict P hOwi (f ^ L • restrict P (inf_le_right : U i ⊓ W ≤ W) s) :=
          congrArg (restrict P hOwi) (htL i)
        _ = _ := by rw [restrict_smul, restrict_comp]
    have hj : restrict P ((inf_le_left : O ⊓ W ≤ O).trans (inf_le_right : O ≤ U j)) (tL j) =
        f ^ L • restrict P (inf_le_right : O ⊓ W ≤ W) s := by
      calc
        _ = restrict P hOwj (restrict P (inf_le_left : U j ⊓ W ≤ U j) (tL j)) := by
          rw [restrict_comp]
        _ = restrict P hOwj (f ^ L • restrict P (inf_le_right : U j ⊓ W ≤ W) s) :=
          congrArg (restrict P hOwj) (htL j)
        _ = _ := by rw [restrict_smul, restrict_comp]
    have hz : restrict P (inf_le_left : O ⊓ W ≤ O) z = 0 := by
      change ((P.obj.map (homOfLE (inf_le_left : O ⊓ W ≤ O)).op).hom)
        (restrict P (inf_le_left : O ≤ U i) (tL i) -
          restrict P (inf_le_right : O ≤ U j) (tL j)) = 0
      rw [map_sub]
      change restrict P (inf_le_left : O ⊓ W ≤ O)
          (restrict P (inf_le_left : O ≤ U i) (tL i)) -
        restrict P (inf_le_left : O ⊓ W ≤ O)
          (restrict P (inf_le_right : O ≤ U j) (tL j)) = 0
      rw [restrict_comp, hi, restrict_comp, hj]
      simp
    obtain ⟨m, hm⟩ := hoverlap i j z hz
    exact ⟨m, hm⟩

  choose m hm using hdiff
  let K : ℕ := Finset.univ.sup fun p : ι × ι => m p.1 p.2
  have hmK (i j : ι) : m i j ≤ K := by
    dsimp [K]
    exact Finset.le_sup (f := fun p : ι × ι => m p.1 p.2) (Finset.mem_univ (i, j))
  let v (i : ι) : Section P (U i) := f ^ K • tL i
  have hv_compat : TopCat.Presheaf.IsCompatible P.obj U v := by
    intro i j
    change restrict P (inf_le_left : U i ⊓ U j ≤ U i) (f ^ K • tL i) =
      restrict P (inf_le_right : U i ⊓ U j ≤ U j) (f ^ K • tL j)
    rw [restrict_smul, restrict_smul]
    have hkill := hm i j
    have hk := congrArg (fun x => f ^ (K - m i j) • x) hkill
    rw [smul_zero, ← mul_smul, ← pow_add, Nat.sub_add_cancel (hmK i j)] at hk
    rw [smul_sub, sub_eq_zero] at hk
    simpa [tL] using hk
  obtain ⟨a, ha, -⟩ := TopCat.Sheaf.existsUnique_gluing'
    P U V (fun i => homOfLE (hUiV i)) hcover v hv_compat
  refine ⟨L + K, a, ?_⟩
  have hWcover : W ≤ ⨆ i, U i ⊓ W := by
    calc
      W ≤ W ⊓ V := le_inf le_rfl hWV
      _ ≤ W ⊓ ⨆ i, U i := inf_le_inf_left W hcover
      _ = ⨆ i, W ⊓ U i := by rw [inf_iSup_eq]
      _ = ⨆ i, U i ⊓ W := iSup_congr fun i => inf_comm _ _
  refine TopCat.Sheaf.eq_of_locally_eq' P (fun i => U i ⊓ W) W
    (fun i => homOfLE (show U i ⊓ W ≤ W from inf_le_right)) hWcover
    (restrict P hWV a) (f ^ (L + K) • s) ?_
  intro i
  change restrict P (inf_le_right : U i ⊓ W ≤ W) (restrict P hWV a) =
    restrict P (inf_le_right : U i ⊓ W ≤ W) (f ^ (L + K) • s)
  have hleft : restrict P (inf_le_right : U i ⊓ W ≤ W) (restrict P hWV a) =
      restrict P (inf_le_left : U i ⊓ W ≤ U i) (restrict P (hUiV i) a) := by
    simp only [restrict_comp]
  rw [hleft]
  calc
    restrict P (inf_le_left : U i ⊓ W ≤ U i) (restrict P (hUiV i) a) =
        restrict P (inf_le_left : U i ⊓ W ≤ U i) (v i) := congrArg _ (ha i)
    _ = restrict P (inf_le_right : U i ⊓ W ≤ W) (f ^ (L + K) • s) := by
      dsimp [v]
      rw [restrict_smul, htL i, restrict_smul]
      rw [pow_add, mul_smul]
      exact smul_comm (f ^ K) (f ^ L) (restrict P (inf_le_right : U i ⊓ W ≤ W) s)

private def restrictionLinearMap (P : TopCat.Sheaf (ModuleCat.{u} R) X)
    {U V : Opens X} (h : U ≤ V) :
    Section P V →ₗ[R] Section P U :=
  ((P.obj.map (homOfLE h).op).hom)

/-- If restriction is a localization on every member of a finite open cover
and every pairwise overlap (with respect to the chosen open W), then restriction
from the whole open V to W is a localization. The target endomorphism must make
f a unit; for W=V∩D(f), this is the usual principal-open condition.
-/
theorem isLocalizedModule_of_finiteOpenCover
    (P : TopCat.Sheaf (ModuleCat.{u} R) X)
    {ι : Type u} [Finite ι]
    (V W : Opens X) (hWV : W ≤ V) (U : ι → Opens X)
    (hUiV : ∀ i, U i ≤ V) (hcover : V ≤ ⨆ i, U i)
    (f : R)
    (hunit : IsUnit (algebraMap R
      (Module.End R (P.obj.obj (op W))) f))
    (hlocal : ∀ i, IsLocalizedModule.Away f
      (P.obj.map (homOfLE (inf_le_left : U i ⊓ W ≤ U i)).op).hom)
    (hoverlap : ∀ i j, IsLocalizedModule.Away f
      (P.obj.map (homOfLE (inf_le_left : (U i ⊓ U j) ⊓ W ≤ U i ⊓ U j)).op).hom) :
    IsLocalizedModule.Away f (P.obj.map (homOfLE hWV).op).hom := by
  apply IsLocalizedModule.Away.mk_of_addCommGroup hunit
  · intro s
    have hlocalLift : ∀ i, ∃ n : ℕ, ∃ t : Section P (U i),
        restrictionLinearMap P (inf_le_left : U i ⊓ W ≤ U i) t =
          f ^ n • restrictionLinearMap P (inf_le_right : U i ⊓ W ≤ W) s := by
      intro i
      have : IsLocalizedModule.Away f
          (restrictionLinearMap P (inf_le_left : U i ⊓ W ≤ U i)) := hlocal i
      obtain ⟨⟨t, ⟨_, n, rfl⟩⟩, ht⟩ :=
        IsLocalizedModule.surj (Submonoid.powers f)
          (restrictionLinearMap P (inf_le_left : U i ⊓ W ≤ U i))
          (restrictionLinearMap P (inf_le_right : U i ⊓ W ≤ W) s)
      exact ⟨n, t, ht.symm⟩
    have hlocalOverlap : ∀ i j (z : Section P (U i ⊓ U j)),
        restrictionLinearMap P
          (inf_le_left : (U i ⊓ U j) ⊓ W ≤ U i ⊓ U j) z = 0 →
        ∃ n : ℕ, f ^ n • z = 0 := by
      intro i j z hz
      have : IsLocalizedModule.Away f
          (restrictionLinearMap P (inf_le_left : (U i ⊓ U j) ⊓ W ≤ U i ⊓ U j)) := hoverlap i j
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
          (restrictionLinearMap P
            (inf_le_left : (U i ⊓ U j) ⊓ W ≤ U i ⊓ U j))).mp hz
      exact ⟨n, hn⟩
    obtain ⟨n, t, ht⟩ := finiteOpenCover_exists_pow_smul_lift
      P V W hWV U hUiV hcover f s hlocalLift hlocalOverlap
    exact ⟨n, t, ht.symm⟩
  · intro t ht
    have ht' : restrictionLinearMap P hWV t = 0 := ht
    have hlocalKill : ∀ i, ∃ n : ℕ,
        f ^ n • restrictionLinearMap P (hUiV i) t = 0 := by
      intro i
      have hzero : restrictionLinearMap P
          (inf_le_left : U i ⊓ W ≤ U i)
          (restrictionLinearMap P (hUiV i) t) = 0 := by
        calc
          _ = restrictionLinearMap P (inf_le_right : U i ⊓ W ≤ W)
                (restrictionLinearMap P hWV t) := by
              exact (restrict_comp P _ _ t).trans (restrict_comp P _ _ t).symm
          _ = 0 := by rw [ht']; simp
      have : IsLocalizedModule.Away f
          (restrictionLinearMap P (inf_le_left : U i ⊓ W ≤ U i)) := hlocal i
      obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers f)
          (restrictionLinearMap P (inf_le_left : U i ⊓ W ≤ U i))).mp hzero
      exact ⟨n, hn⟩
    exact finiteOpenCover_pow_smul_eq_zero P U hUiV hcover f t hlocalKill

end ProjectSinthome.EGAI.OpenGluing
