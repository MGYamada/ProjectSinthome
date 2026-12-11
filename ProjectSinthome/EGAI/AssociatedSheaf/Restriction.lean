module

public import ProjectSinthome.EGAI.QuasicoherentFunctoriality
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange

/-! Restriction of the associated sheaf to a basic open in EGA I.1.3.6. -/

public section

open AlgebraicGeometry CategoryTheory
open ProjectSinthome.EGAI.QuasicoherentFunctoriality

open scoped TensorProduct

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.6: on `D(f)` identified with `Spec(R_f)`, the associated sheaf
restricts to the sheaf of `M_f`. -/
noncomputable def restrictTildeAwayIso {R : CommRingCat.{u}} (f : R) (M : ModuleCat R) :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (f : R)))))).obj (tilde M) ≅
      tilde (ModuleCat.of (Localization.Away (f : R)) (LocalizedModule.Away (f : R) M)) := by
  let Rf := CommRingCat.of (Localization.Away (f : R))
  let a : R ⟶ Rf := CommRingCat.ofHom (algebraMap R _)
  let j := Spec.map a
  letI : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway f
  let e : Scheme.Modules.restrictFunctor j ≅ Scheme.Modules.pullback j :=
    Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j)
  let T := (ModuleCat.restrictScalars a.hom).obj (ModuleCat.of Rf Rf)
  letI : IsScalarTower R Rf T := ⟨fun r s x => by
    let x' : Rf := x
    calc
      _ = (r • s : Rf) * x' := rfl
      _ = (algebraMap R Rf r) * (s * x') := by rw [Algebra.smul_def, mul_assoc]
      _ = _ := rfl⟩
  let eR : T ≃ₗ[Rf] Rf :=
    { __ := AddEquiv.refl _
      map_smul' _ _ := rfl }
  let eA : (ModuleCat.extendScalars a.hom).obj M ≅ ModuleCat.of Rf (Rf ⊗[R] M) :=
    (TensorProduct.AlgebraTensorModule.congr (R := R) eR (.refl R M)).toModuleIso
  exact e.app (tilde M) ≪≫ (tildePullbackIso a).app M ≪≫
    (tilde.functor Rf).mapIso (eA ≪≫ (LocalizedModule.equivTensorProduct
      (Submonoid.powers (f : R)) M).symm.toModuleIso)

end ProjectSinthome.EGAI.AssociatedSheaf
