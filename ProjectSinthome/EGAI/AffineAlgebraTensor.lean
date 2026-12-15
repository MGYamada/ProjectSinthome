module

public import ProjectSinthome.EGAI.AffineAlgebraModules
public import ProjectSinthome.EGAI.AssociatedSheaf.SheafTensor
public import ProjectSinthome.EGAI.AssociatedSheaf.Subobjects

public section

open AlgebraicGeometry CategoryTheory AlgebraicGeometry.StructureSheaf TopologicalSpace Opposite TensorProduct
open ProjectSinthome.EGAI.QuasicoherentFunctoriality ProjectSinthome.EGAI.AssociatedSheaf
open scoped AlgebraicGeometry

universe u
namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

noncomputable abbrev affineAlgebraModulePresheaf (M : ModuleCat S) :
    PresheafOfModulesOfCommRing (affineCommAlgebraSheaf φ).obj :=
  (PresheafOfModules.pushforward₀OfCommRingCat
    (Opens.map (Spec.map φ).base) (Spec S).sheaf.obj).obj
      (moduleStructurePresheaf (S : Type u) (M : Type u))

variable (M N : ModuleCat S)

noncomputable def affineAlgebraTensorPresheafMap :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (affineAlgebraModulePresheaf φ M) (affineAlgebraModulePresheaf φ N) ⟶
    affineAlgebraModulePresheaf φ (ModuleCat.of S (M ⊗[S] N)) := by
  let G := PresheafOfModules.pushforward₀OfCommRingCat
    (Opens.map (Spec.map φ).base) (Spec S).sheaf.obj
  change G.obj (PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (moduleStructurePresheaf (S : Type u) (M : Type u))
    (moduleStructurePresheaf (S : Type u) (N : Type u))) ⟶
      G.obj (moduleStructurePresheaf (S : Type u) (M ⊗[S] N))
  exact G.map (rawOpenTensorPresheafHom (R := (S : Type u)) (M := (M : Type u))
    (N := (N : Type u)))

set_option backward.isDefEq.respectTransparency false in
theorem affineAlgebraTensorPresheafMap_isIso_basicOpen (f : R) :
    IsIso ((affineAlgebraTensorPresheafMap φ M N).app
      (op (PrimeSpectrum.basicOpen f))) := by
  change IsIso ((rawOpenTensorPresheafHom (R := (S : Type u))
    (M := (M : Type u)) (N := (N : Type u))).app
      (op ((Opens.map (Spec.map φ).base).obj (PrimeSpectrum.basicOpen f))))
  rw [SpecMap_preimage_basicOpen]
  exact rawOpenTensorPresheafHom_app_isIso (R := (S : Type u))
    (M := (M : Type u)) (N := (N : Type u)) (φ.hom f)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.13. Associated modules commute with the tensor product over the associated algebra. -/
noncomputable def affineAlgebraSheafTensorIso :
    (PresheafOfModules.sheafification (𝟙 (affineAlgebraSheaf φ).obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (affineAlgebraModulePresheaf φ M) (affineAlgebraModulePresheaf φ N)) ≅
    (affineAlgebraModuleFunctor φ).obj (ModuleCat.of S (M ⊗[S] N)) := by
  let P : PresheafOfModules (affineAlgebraSheaf φ).obj :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (affineAlgebraModulePresheaf φ M) (affineAlgebraModulePresheaf φ N)
  let Q := (affineAlgebraModuleFunctor φ).obj (ModuleCat.of S (M ⊗[S] N))
  let t : P ⟶ Q.val := affineAlgebraTensorPresheafMap φ M N
  let F := PresheafOfModules.sheafification (𝟙 (affineAlgebraSheaf φ).obj)
  have h (f : R) : IsIso (t.app (op (PrimeSpectrum.basicOpen f))) :=
    affineAlgebraTensorPresheafMap_isIso_basicOpen φ M N f
  have ht : IsIso (F.map t) := isIso_sheafification_of_basicOpen_isIso t h
  let E := PresheafOfModules.sheafificationAdjunction (𝟙 (affineAlgebraSheaf φ).obj)
  exact @asIso _ _ _ _ (F.map t) ht ≪≫
    (show F.obj Q.val ≅ Q from asIso (E.counit.app Q))

section IdealAction

open CategoryTheory.Limits

variable (I : Ideal S)

local notation "F" => affineAlgebraModuleFunctor φ

/-- The action of an associated ideal on its tensor product with an associated module. -/
noncomputable def affineAlgebraSheafIdealAction :
    (PresheafOfModules.sheafification (𝟙 (affineAlgebraSheaf φ).obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (affineAlgebraModulePresheaf φ (ModuleCat.of S I))
        (affineAlgebraModulePresheaf φ M)) ⟶ (F).obj M :=
  (affineAlgebraSheafTensorIso φ (ModuleCat.of S I) M).hom ≫
    (F).map (AssociatedSheaf.idealActionMap I M)

/-- EGA I.1.3.13. The image of the associated ideal's action is the associated
sheaf of the product of the ideal and the module. -/
noncomputable def affineAlgebraSheafIdealActionImageIso :
    image (affineAlgebraSheafIdealAction φ M I) ≅
      (F).obj (ModuleCat.of S (↥(I • (⊤ : Submodule S M) : Submodule S M))) := by
  let t := (affineAlgebraSheafTensorIso φ (ModuleCat.of S I) M).hom
  let f := AssociatedSheaf.idealActionMap I M
  let g := (F).map f
  have : PreservesColimitsOfSize.{u, u} (F) := affineAlgebraModuleFunctor_preservesColimits φ
  have := affineAlgebraModuleFunctor_preservesHomology φ
  have := (F).preservesFiniteLimits_of_preservesHomology
  let e := eqToIso (congrArg (fun P : Submodule S M => ModuleCat.of S P)
    (AssociatedSheaf.range_idealActionMap I M))
  exact (imageSubobjectIso (t ≫ g)).symm ≪≫
    Subobject.isoOfEq _ _ (imageSubobject_iso_comp t g) ≪≫ imageSubobjectIso g ≪≫
    PreservesImage.iso (F) f ≪≫ (F).mapIso (ModuleCat.imageIsoRange f ≪≫ e)

end IdealAction

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
