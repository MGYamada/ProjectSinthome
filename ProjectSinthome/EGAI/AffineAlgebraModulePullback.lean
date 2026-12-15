module

public import ProjectSinthome.EGAI.AffineAlgebraPullback
public import ProjectSinthome.EGAI.AffineAlgebraModules

/-! Inverse image for modules over an associated affine algebra. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {R S B : CommRingCat.{u}} (a : R ⟶ S) (φ : R ⟶ B)

local notation "A" => affineBaseChangedAlgebra a φ
local notation "i" => affineBaseChangedAlgebraHom a φ
local notation "j" => affineBaseChangedAlgebraIncl a φ
set_option quotPrecheck false in
local notation "openPreimage" => (Opens.map (Spec.map a).base)
set_option quotPrecheck false in
local notation "G" => (TopCat.Sheaf.pushforward CommRingCat (Spec.map a).base)

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraBaseChange_top :
    globalAlgebraMap ((G).obj (affineCommAlgebraSheaf i))
      (affineCommAlgebraSheafHom a ≫ (G).map (affineCommAlgebraSheafHom i)) =
        φ ≫ j ≫ affineAlgebraSectionMap i ⊤ := by
  change (Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop ≫
    (affineCommAlgebraSheafHom i).hom.app (op ⊤) = _
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  change a ≫ globalAlgebraMap (affineCommAlgebraSheaf i) (affineCommAlgebraSheafHom i) = _
  rw [globalAlgebraMap_affine, ← Category.assoc,
    (affineBaseChangedAlgebraCocone a φ).condition, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The map from the associated algebra sheaf to the direct image of its scalar extension. -/
noncomputable def affineAlgebraBaseChangeRingMap :
    affineAlgebraSheaf φ ⟶ ((openPreimage).sheafPushforwardContinuous _ _ _).obj (affineAlgebraSheaf i) := by
  let C := sheafCompose (Opens.grothendieckTopology (Spec R)) (forget₂ CommRingCat RingCat)
  exact C.map (affineAlgebraMorphismFromGlobal φ ((G).obj (affineCommAlgebraSheaf i))
    (affineCommAlgebraSheafHom a ≫ (G).map (affineCommAlgebraSheafHom i))
    (j ≫ affineAlgebraSectionMap i ⊤) (affineAlgebraBaseChange_top a φ).symm)

set_option backward.isDefEq.respectTransparency false in
theorem affineAlgebraBaseChangeRingMap_appTop :
    ((affineAlgebraBaseChangeRingMap a φ).hom.app (op ⊤)).hom.comp
      (affineAlgebraSectionMap φ ⊤).hom =
    (j ≫ affineAlgebraSectionMap i ⊤).hom := by
  exact congrArg CommRingCat.Hom.hom
    (affineAlgebraMorphismFromGlobal_appTop φ ((G).obj (affineCommAlgebraSheaf i))
      (affineCommAlgebraSheafHom a ≫ (G).map (affineCommAlgebraSheafHom i))
      (j ≫ affineAlgebraSectionMap i ⊤) (affineAlgebraBaseChange_top a φ).symm)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineAlgebraBaseChangeModuleΓIso :
    SheafOfModules.pushforward (F := openPreimage) (affineAlgebraBaseChangeRingMap a φ) ⋙
      affineAlgebraModuleΓ φ ≅
      affineAlgebraModuleΓ i ⋙ ModuleCat.restrictScalars (j).hom := by
  refine NatIso.ofComponents (fun M => ?_) (fun f => ?_)
  · let P := ((SheafOfModules.pushforward (F := openPreimage) (affineAlgebraBaseChangeRingMap a φ) ⋙
      affineAlgebraModuleΓ φ).obj M)
    let Q := ((affineAlgebraModuleΓ i ⋙ ModuleCat.restrictScalars (j).hom).obj M)
    change P ≅ Q
    let e : (P : Type u) ≃ₗ[(B : Type u)] (Q : Type u) :=
      { __ := AddEquiv.refl _
        map_smul' := fun b x => by
          let T := (affineAlgebraSheaf i).obj.obj (op ⊤)
          let y : M.val.obj (op ⊤) := x
          let r : T := (affineAlgebraBaseChangeRingMap a φ).hom.app (op ⊤)
            (affineAlgebraSectionMap φ ⊤ b)
          let s : T := affineAlgebraSectionMap i ⊤ (j b)
          have h : r = s :=
            congrArg (fun k : B →+* _ => k b) (affineAlgebraBaseChangeRingMap_appTop a φ)
          change r • y = s • y
          exact congrArg (fun t : T => t • y) h }
    exact e.toModuleIso
  · apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.5. Inverse image for modules over the associated algebra sheaf
is associated to the extension of scalars along the canonical algebra map. -/
noncomputable def affineAlgebraModulePullbackIso :
    affineAlgebraModuleFunctor φ ⋙ SheafOfModules.pullback.{u}
        (F := openPreimage) (affineAlgebraBaseChangeRingMap a φ) ≅
      ModuleCat.extendScalars (j).hom ⋙ affineAlgebraModuleFunctor i := by
  let e := SheafOfModules.pullbackPushforwardAdjunction.{u}
    (F := openPreimage) (affineAlgebraBaseChangeRingMap a φ)
  let left := (affineAlgebraModuleAdjunction φ).comp e
  let right := (ModuleCat.extendRestrictScalarsAdj (j).hom).comp (affineAlgebraModuleAdjunction i)
  exact Adjunction.leftAdjointUniq
    (left.ofNatIsoRight (affineAlgebraBaseChangeModuleΓIso a φ)) right

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
