module

public import ProjectSinthome.EGAI.AffineAlgebra
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.Algebra.DirectSum.Module

/-! Localization and direct sums of graded algebra and module components. -/

public section

open scoped TensorProduct Pointwise

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

section Decomposition

variable {R S M N ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [Module S N] [IsScalarTower R S N] [DecidableEq ι]
  (W : Submonoid R) [IsLocalization W S] (f : M →ₗ[R] N) [IsLocalizedModule W f]

/-- Localization sends a direct-sum decomposition to the decomposition by
the localizations of the summands. -/
theorem isInternal_localized (P : ι → Submodule R M) (hP : DirectSum.IsInternal P) :
    DirectSum.IsInternal (fun i => (P i).localized' S W f) := by
  let E := (IsLocalizedModule.isBaseChange W S f).equiv
  have he (i : ι) : (P i).localized' S W f = Submodule.orderIsoMapComap E ((P i).baseChange S) := by
    change (P i).localized' S W f = ((P i).baseChange S).map E.toLinearMap
    rw [Submodule.localized'_eq_span, Submodule.baseChange_eq_span,
      Submodule.map_span, Submodule.map_coe, Set.image_image]
    have hE : (fun m : M => E ((TensorProduct.mk R S M 1) m)) = f := by
      funext m
      exact (IsBaseChange.equiv_tmul _ _ _).trans (one_smul S (f m))
    exact congrArg (fun g : M → N => Submodule.span S (g '' (P i : Set M))) hE.symm
  rw [show (fun i => (P i).localized' S W f) =
    (Submodule.orderIsoMapComap E) ∘ (fun i => (P i).baseChange S) from funext he]
  obtain ⟨hInd, hTop⟩ := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mp
    (hP.baseChange (S := S))
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hInd.map_orderIso (Submodule.orderIsoMapComap E), ?_⟩
  change (⨆ i, Submodule.orderIsoMapComap E ((P i).baseChange S)) = ⊤
  rw [← (Submodule.orderIsoMapComap E).map_iSup, hTop, OrderIso.map_top]

end Decomposition

section GradedAlgebra

variable {R S A B ι : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [DecidableEq ι] [AddMonoid ι]
  (W : Submonoid R) [IsLocalization W S] (f : A →ₐ[R] B) [IsLocalizedModule W f.toLinearMap]

/-- Localizing a graded algebra carries its grading to the localizations of the
homogeneous components. -/
@[instance_reducible]
noncomputable def localizedGradedAlgebra (P : ι → Submodule R A) [GradedAlgebra P] :
    GradedAlgebra (fun i => (P i).localized' S W f.toLinearMap) where
  __ := (isInternal_localized W f.toLinearMap P (DirectSum.Decomposition.isInternal P)).chooseDecomposition
  one_mem := by
    rw [Submodule.localized'_eq_span]
    exact Submodule.subset_span ⟨1, SetLike.one_mem_graded P, map_one f⟩
  mul_mem i j := by
    have h : ((P i).localized' S W f.toLinearMap) * ((P j).localized' S W f.toLinearMap) ≤
        (P (i + j)).localized' S W f.toLinearMap := by
      simp only [Submodule.localized'_eq_span]
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨a * b, SetLike.mul_mem_graded ha hb, map_mul f a b⟩
    exact fun _ _ ha hb => Submodule.mul_le.mp h _ ha _ hb

end GradedAlgebra

section GradedModule

variable {R S A B M N ι : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]
  [AddCommGroup M] [Module R M] [Module A M] [AddCommGroup N] [Module R N] [Module S N]
  [Module B N] [IsScalarTower R S N] [IsScalarTower S B N] [SMulCommClass B S N]
  [AddMonoid ι]
  (W : Submonoid R) [IsLocalization W S] (f : A →ₐ[R] B) [IsLocalizedModule W f.toLinearMap]
  (v : M →ₗ[R] N) [IsLocalizedModule W v]

/-- The action of homogeneous elements on homogeneous module elements respects
degrees after localizing the algebra and the module. -/
theorem localized_graded_smul (P : ι → Submodule R A) (Q : ι → Submodule R M)
    (hv : ∀ a m, v (a • m) = f a • v m)
    (hPQ : ∀ i j (a : P i) (m : Q j), (a : A) • (m : M) ∈ Q (i + j))
    (i j : ι) {x : B} {y : N}
    (hx : x ∈ (P i).localized' S W f.toLinearMap) (hy : y ∈ (Q j).localized' S W v) :
    x • y ∈ (Q (i + j)).localized' S W v := by
  rw [Submodule.localized'_eq_span] at hx hy
  let L := (Q (i + j)).localized' S W v
  change x • y ∈ L
  refine Submodule.span_induction₂ (p := fun x y _ _ => x • y ∈ L) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨m, hm, rfl⟩
    rw [show f.toLinearMap a = f a from rfl, ← hv]
    change v (a • m) ∈ (Q (i + j)).localized' S W v
    rw [Submodule.localized'_eq_span]
    exact Submodule.subset_span ⟨a • m, hPQ i j ⟨a, ha⟩ ⟨m, hm⟩, rfl⟩
  · intro y _
    rw [zero_smul]
    exact L.zero_mem
  · intro x _
    rw [smul_zero]
    exact L.zero_mem
  · intro x x' y _ _ _ h h'
    rw [add_smul]
    exact L.add_mem h h'
  · intro x y y' _ _ _ h h'
    rw [smul_add]
    exact L.add_mem h h'
  · intro r x y _ _ h
    rw [smul_assoc]
    exact L.smul_mem r h
  · intro r x y _ _ h
    rw [smul_comm]
    exact L.smul_mem r h

end GradedModule

section AssociatedSummands

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

variable {R : CommRingCat.{u}} {M : ModuleCat R} {I : Type u}
  (P : I → Submodule R M) [DecidableEq I]

noncomputable def moduleSummandCofan : Cofan (fun i => ModuleCat.of R (P i)) :=
  Cofan.mk M fun i => ModuleCat.ofHom (P i).subtype

private noncomputable def moduleSummandCofanIsColimit (h : DirectSum.IsInternal P) :
    IsColimit (moduleSummandCofan P) := by
  let _ := h.chooseDecomposition
  let e := DirectSum.decomposeLinearEquiv P
  refine Cofan.IsColimit.mk _ (fun c => ModuleCat.ofHom
    ((DirectSum.toModule R I c.pt (fun i => (c.inj i).hom)).comp e.toLinearMap)) ?_ ?_
  · intro c i
    apply ModuleCat.hom_ext
    ext x
    change DirectSum.toModule R I c.pt (fun j => (c.inj j).hom) (e (x : M)) = (c.inj i).hom x
    rw [DirectSum.decomposeLinearEquiv_apply_coe]
    exact DirectSum.toModule_lof _ _ _
  · intro c m hm
    apply ModuleCat.hom_ext
    apply (LinearMap.cancel_right e.symm.surjective).mp
    apply DirectSum.linearMap_ext
    intro i
    ext x
    change m.hom (e.symm (DirectSum.lof R I (fun i => P i) i x)) =
      DirectSum.toModule R I c.pt (fun i => (c.inj i).hom) (e (e.symm
        (DirectSum.lof R I (fun i => P i) i x)))
    rw [LinearEquiv.apply_symm_apply, DirectSum.toModule_lof]
    have he := DFunLike.congr_fun (DirectSum.decomposeLinearEquiv_symm_comp_lof P (i := i)) x
    change e.symm (DirectSum.lof R I (fun i => P i) i x) = x.val at he
    rw [he]
    exact DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (hm i)) x

/-- The associated sheaf is the direct sum of the associated homogeneous
components whenever the module has the corresponding internal direct sum. -/
noncomputable def tildeSummandCofanIsColimit (h : DirectSum.IsInternal P) :
    IsColimit ((tilde.functor R).mapCocone (moduleSummandCofan P)) :=
  isColimitOfPreserves (tilde.functor R) (moduleSummandCofanIsColimit P h)

end AssociatedSummands

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
