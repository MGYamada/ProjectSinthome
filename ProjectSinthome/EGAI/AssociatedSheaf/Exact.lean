module

public import ProjectSinthome.EGAI.AssociatedSheaf
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-! Exactness of the affine associated-module sheaf functor. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.StructureSheaf

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : CommRingCat.{u}} {M N : ModuleCat R}

private theorem localizations_comapFun_id (f : M ⟶ N) (p : PrimeSpectrum.Top R)
    (z : LocalizedModule p.asIdeal.primeCompl M) :
    Localizations.comapFun (σ := RingHom.id R) f.hom p z =
      IsLocalizedModule.map p.asIdeal.primeCompl (LocalizedModule.mkLinearMap _ M)
        (LocalizedModule.mkLinearMap _ N) f.hom z := by
  induction z using LocalizedModule.induction_on with
  | _ m s =>
    erw [Localizations.comapFun_mk]

set_option backward.isDefEq.respectTransparency false in
private theorem tilde_map_app_injective (f : M ⟶ N) [Mono f]
    (U : (Spec R).Opensᵒᵖ) : Function.Injective ((tilde.map f).val.app U) := by
  intro s t h
  apply Subtype.ext
  funext p
  have h' := congrArg (fun x => x.val p) h
  change Localizations.comapFun (σ := RingHom.id R) f.hom p.val (s.val p) =
    Localizations.comapFun (σ := RingHom.id R) f.hom p.val (t.val p) at h'
  simp only [localizations_comapFun_id] at h'
  exact IsLocalizedModule.map_injective p.val.asIdeal.primeCompl
    (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N)
    f.hom ((ModuleCat.mono_iff_injective f).mp inferInstance) h'

instance tilde_preservesMonomorphisms : (tilde.functor R).PreservesMonomorphisms where
  preserves f hf := by
    constructor
    intro Z g h heq
    ext U s
    exact tilde_map_app_injective f (Opposite.op U) (congrArg (fun k => k.val.app (Opposite.op U) s) heq)

/-- EGA I.1.3.5: the associated sheaf functor is exact. -/
instance tilde_preservesHomology : (tilde.functor R).PreservesHomology :=
  Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- EGA I.1.3.8: a module vanishes if and only if its associated sheaf vanishes. -/
theorem isZero_tilde_iff (M : ModuleCat R) : IsZero (tilde M) ↔ IsZero M := by
  rw [IsZero.iff_id_eq_zero, IsZero.iff_id_eq_zero]
  change 𝟙 ((tilde.functor R).obj M) = 0 ↔ 𝟙 M = 0
  rw [← (tilde.functor R).map_id, ← (tilde.functor R).map_zero]
  exact (tilde.functor R).map_injective.eq_iff

/-- The associated map is monic exactly when the module map is monic. -/
theorem mono_tilde_map_iff (f : M ⟶ N) : Mono ((tilde.functor R).map f) ↔ Mono f :=
  ⟨(tilde.functor R).mono_of_mono_map, fun _ => inferInstance⟩

/-- The associated map is epic exactly when the module map is epic. -/
theorem epi_tilde_map_iff (f : M ⟶ N) : Epi ((tilde.functor R).map f) ↔ Epi f :=
  ⟨(tilde.functor R).epi_of_epi_map, fun _ => inferInstance⟩

/-- The associated map is an isomorphism exactly when the module map is an isomorphism. -/
theorem isIso_tilde_map_iff (f : M ⟶ N) : IsIso ((tilde.functor R).map f) ↔ IsIso f :=
  ⟨fun _ => isIso_of_reflects_iso f (tilde.functor R), fun _ => inferInstance⟩

/-- EGA I.1.3.9(i): association carries kernels to kernels. -/
noncomputable def tildeKernelIso (f : M ⟶ N) :
    (tilde.functor R).obj (kernel f) ≅ kernel ((tilde.functor R).map f) := by
  letI := (tilde.functor R).preservesFiniteLimits_of_preservesHomology
  exact PreservesKernel.iso _ _

/-- EGA I.1.3.9(i): association carries images to images. -/
noncomputable def tildeImageIso (f : M ⟶ N) :
    (tilde.functor R).obj (Abelian.image f) ≅ Abelian.image ((tilde.functor R).map f) := by
  letI := (tilde.functor R).preservesFiniteLimits_of_preservesHomology
  exact Abelian.PreservesImage.iso _ _

/-- EGA I.1.3.9(i): association carries cokernels to cokernels. -/
noncomputable def tildeCokernelIso (f : M ⟶ N) :
    (tilde.functor R).obj (cokernel f) ≅ cokernel ((tilde.functor R).map f) :=
  PreservesCokernel.iso _ _

instance moduleSpecΓ_preservesZeroMorphisms :
    (moduleSpecΓFunctor (R := R)).PreservesZeroMorphisms where
  map_zero X Y := by rfl

/-- EGA I.1.3.11: global sections preserve and reflect exactness on associated sheaves. -/
theorem globalSections_exact_iff_of_essImage (S : ShortComplex (Spec R).Modules)
    (h₁ : (tilde.functor R).essImage S.X₁) (h₂ : (tilde.functor R).essImage S.X₂)
    (h₃ : (tilde.functor R).essImage S.X₃) :
    S.Exact ↔ (S.map moduleSpecΓFunctor).Exact := by
  let ε := (tilde.adjunction (R := R)).counit
  let e := S.mapNatTrans ε
  have : IsIso e.τ₁ := isIso_fromTildeΓ_iff.mpr h₁
  have : IsIso e.τ₂ := isIso_fromTildeΓ_iff.mpr h₂
  have : IsIso e.τ₃ := isIso_fromTildeΓ_iff.mpr h₃
  have : IsIso e := ShortComplex.isIso_of_isIso e
  exact (ShortComplex.exact_iff_of_iso (asIso e)).symm.trans
    ((S.map moduleSpecΓFunctor).exact_map_iff_of_faithful (tilde.functor R))

end ProjectSinthome.EGAI.AssociatedSheaf
