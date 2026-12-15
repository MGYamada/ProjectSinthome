module

public import ProjectSinthome.EGAI.AssociatedSheaf.Subobjects
public import ProjectSinthome.EGAI.QuasicoherentFunctoriality

/-! Images of associated arrows after affine inverse image. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ChangeOfRings TensorProduct

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

open AssociatedSheaf

section GeneralImage

variable {R S : CommRingCat.{u}} {M N : ModuleCat R} (φ : R ⟶ S)

/-- Naturality of the inverse-image/extension comparison identifies the two
arrows associated to any module map. -/
theorem tildePullbackIso_map (f : M ⟶ N) :
    ((tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ)).map f) ≫
      (tildePullbackIso φ).hom.app N =
    (tildePullbackIso φ).hom.app M ≫
      ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).map f) :=
  (tildePullbackIso φ).hom.naturality f

/-- The categorical images of corresponding arrows under the inverse-image
and extension comparison are canonically isomorphic. -/
noncomputable def tildePullbackImageIso (f : M ⟶ N) :
    Abelian.image ((tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ)).map f) ≅
      Abelian.image ((ModuleCat.extendScalars φ.hom ⋙ tilde.functor S).map f) := by
  let G := tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ)
  let H := ModuleCat.extendScalars φ.hom ⋙ tilde.functor S
  let a := G.map f
  let b := H.map f
  let α := (tildePullbackIso φ).hom
  have h : a ≫ α.app N = α.app M ≫ b := α.naturality f
  exact Abelian.imageIsoImage a ≪≫
    (imageSubobjectIso a).symm ≪≫
    (imageSubobjectCompIso a (α.app N)).symm ≪≫
    Subobject.isoOfEq _ _ (congrArg (fun k => imageSubobject k) h) ≪≫
    Subobject.isoOfEq _ _ (imageSubobject_iso_comp (α.app M) b) ≪≫
    imageSubobjectIso b ≪≫ (Abelian.imageIsoImage b).symm

/-- The ideal-action image comparison after inverse image to an affine base
change. This is the sheaf-level canonical image statement underlying the
ideal-action formula. -/
noncomputable def pullbackTildeIdealActionImageIso (I : Ideal R) (M : ModuleCat R) :
    Abelian.image ((Scheme.Modules.pullback (Spec.map φ)).map
      ((tilde.functor R).map (AssociatedSheaf.idealActionMap I M))) ≅
    Abelian.image ((tilde.functor S).map
      ((ModuleCat.extendScalars φ.hom).map (AssociatedSheaf.idealActionMap I M))) := by
  let G := tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ)
  let H := ModuleCat.extendScalars φ.hom ⋙ tilde.functor S
  change Abelian.image (G.map (AssociatedSheaf.idealActionMap I M)) ≅
    Abelian.image (H.map (AssociatedSheaf.idealActionMap I M))
  exact tildePullbackImageIso φ (AssociatedSheaf.idealActionMap I M)


/-- The image of the pulled-back ideal action is associated to the image of
the extended action map. -/
noncomputable def pullbackTildeIdealActionImageToExtendedModuleImageIso
    (I : Ideal R) (M : ModuleCat R) :
    Abelian.image ((Scheme.Modules.pullback (Spec.map φ)).map
      ((tilde.functor R).map (AssociatedSheaf.idealActionMap I M))) ≅
    (tilde.functor S).obj
      (Abelian.image ((ModuleCat.extendScalars φ.hom).map
        (AssociatedSheaf.idealActionMap I M))) := by
  exact pullbackTildeIdealActionImageIso φ I M ≪≫
    (AssociatedSheaf.tildeImageIso
      ((ModuleCat.extendScalars φ.hom).map (AssociatedSheaf.idealActionMap I M))).symm


end GeneralImage

section ExtendedIdealAction

variable {R S : CommRingCat.{u}} (a : R ⟶ S) (I : Ideal R) (M : ModuleCat.{u} S)

local notation "res" => ModuleCat.restrictScalars a.hom
local notation "E" => ModuleCat.extendScalars a.hom

/-- The ideal action on the target module, induced by the original ideal and the
scalar-extension counit. -/
noncomputable def affineExtendedIdealActionMap :
    (E).obj (ModuleCat.of R (I ⊗[R] (res).obj M)) ⟶ M :=
  (ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv _ M
    |>.symm (AssociatedSheaf.idealActionMap I ((res).obj M))

set_option backward.isDefEq.respectTransparency false in
theorem affineExtendedIdealActionMap_unit (y : I ⊗[R] (res).obj M) :
    affineExtendedIdealActionMap a I M ((1 : S) ⊗ₜ[R, a.hom] y) =
      AssociatedSheaf.idealActionMap I ((res).obj M) y := by
  let e := (ModuleCat.extendRestrictScalarsAdj a.hom).homEquiv
    (ModuleCat.of R (I ⊗[R] (res).obj M)) M
  let q := AssociatedSheaf.idealActionMap I ((res).obj M)
  have h := e.apply_symm_apply q
  exact congrArg (fun (g : ModuleCat.of R (I ⊗[R] (res).obj M) ⟶ (res).obj M) => g y) h

set_option backward.isDefEq.respectTransparency false in
/-- The original ideal acting after scalar extension has image the extended ideal product. -/
theorem affineExtendedIdealActionMap_range :
    LinearMap.range (affineExtendedIdealActionMap a I M).hom =
      (I.map a.hom) • (⊤ : Submodule S M) := by
  let P := (I.map a.hom) • (⊤ : Submodule S M)
  let f := affineExtendedIdealActionMap a I M
  let M' := (res).obj M
  let q := AssociatedSheaf.idealActionMap I M'
  let X : ModuleCat R := ModuleCat.of R (I ⊗[R] M')
  let η : X → (E).obj X := fun y => (1 : S) ⊗ₜ[R, a.hom] y
  have hq (x : M) : x ∈ P ↔ (x : M') ∈ LinearMap.range q.hom := by
    let : Algebra R S := a.hom.toAlgebra
    let : Module R M := Module.compHom (M : Type u) a.hom
    let : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
    have h₁ : P.restrictScalars R = I • (⊤ : Submodule R (M : Type u)) :=
      extendedIdeal_smul_eq_restrict (M := (M : Type u)) I
    have h₂ : LinearMap.range q.hom = I • (⊤ : Submodule R (M : Type u)) :=
      AssociatedSheaf.range_idealActionMap I M'
    exact Iff.of_eq (congrArg (fun U : Submodule R (M : Type u) => x ∈ U) (h₁.trans h₂.symm))
  have hη (y : X) : f (η y) = q y := affineExtendedIdealActionMap_unit a I M y
  apply le_antisymm
  · apply LinearMap.range_le_iff_comap.mpr
    have hs : Submodule.span S (Set.range η) = ⊤ := span_extension_unit a X
    apply top_unique
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    change f (η y) ∈ P
    rw [hη]
    exact (hq (q y)).mpr ⟨y, rfl⟩
  · intro x hx
    obtain ⟨y, hy⟩ := (hq x).mp hx
    exact ⟨η y, (hη y).trans hy⟩


local notation "L" => Scheme.Modules.pullback (Spec.map a)

/-- Pull back the action of the original ideal on the restricted module and
apply the scalar-extension counit to the target. -/
noncomputable def pullbackIdealAction :
    (L).obj (tilde (ModuleCat.of R (I ⊗[R] (res).obj M))) ⟶ tilde M :=
  (L).map ((tilde.functor R).map (AssociatedSheaf.idealActionMap I ((res).obj M))) ≫
    (tildePullbackIso a).hom.app ((res).obj M) ≫
    (tilde.functor S).map ((ModuleCat.extendRestrictScalarsAdj a.hom).counit.app M)

set_option backward.isDefEq.respectTransparency false in
/-- The action arrow is the sheaf of the extended ideal action map, composed
with the canonical source comparison. -/
theorem pullbackIdealAction_eq :
    pullbackIdealAction a I M =
      (tildePullbackIso a).hom.app _ ≫ (tilde.functor S).map (affineExtendedIdealActionMap a I M) := by
  let q := AssociatedSheaf.idealActionMap I ((res).obj M)
  let A := ModuleCat.extendRestrictScalarsAdj a.hom
  have hq : affineExtendedIdealActionMap a I M = (E).map q ≫ A.counit.app M :=
    A.homEquiv_symm_apply _ _ q
  change (L).map ((tilde.functor R).map q) ≫
    (tildePullbackIso a).hom.app ((res).obj M) ≫
      (tilde.functor S).map (A.counit.app M) = _
  rw [hq, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ (tilde.functor S).map (A.counit.app M))
    ((tildePullbackIso a).hom.naturality q)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.9. The image of the pulled-back action is the associated sheaf
of the extended ideal product on the target module. -/
noncomputable def pullbackIdealActionImageIso :
    image (pullbackIdealAction a I M) ≅
      tilde (ModuleCat.of S (↥((I.map a.hom) • (⊤ : Submodule S M) : Submodule S M))) := by
  let t := (tildePullbackIso a).hom.app (ModuleCat.of R (I ⊗[R] (res).obj M))
  let f := affineExtendedIdealActionMap a I M
  let g := (tilde.functor S).map f
  let e := eqToIso (congrArg (fun P : Submodule S M => ModuleCat.of S P)
    (affineExtendedIdealActionMap_range a I M))
  have hT := (tilde.functor S).preservesFiniteLimits_of_preservesHomology
  have h : pullbackIdealAction a I M = t ≫ g := pullbackIdealAction_eq a I M
  exact eqToIso (congrArg (fun k => image k) h) ≪≫ (imageSubobjectIso (t ≫ g)).symm ≪≫
    Subobject.isoOfEq _ _ (imageSubobject_iso_comp t g) ≪≫ imageSubobjectIso g ≪≫
    PreservesImage.iso (tilde.functor S) f ≪≫ (tilde.functor S).mapIso (ModuleCat.imageIsoRange f ≪≫ e)

end ExtendedIdealAction

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
