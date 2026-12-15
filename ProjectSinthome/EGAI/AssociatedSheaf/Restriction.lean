module

public import ProjectSinthome.EGAI.QuasicoherentFunctoriality
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Flat.Localization

/-! Restriction of the associated sheaf to a basic open in EGA I.1.3.6. -/

public section

open AlgebraicGeometry CategoryTheory Algebra TensorProduct
open ProjectSinthome.EGAI.QuasicoherentFunctoriality

open scoped TensorProduct

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : CommRingCat.{u}} {M N : ModuleCat R}

set_option backward.isDefEq.respectTransparency false in
private noncomputable def awayExtensionIso (f : R) (P : ModuleCat R) :
    (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap R (Localization (Submonoid.powers (f : R))))).hom).obj P ≅
      ModuleCat.of (CommRingCat.of (Localization (Submonoid.powers (f : R))))
        (TensorProduct (R : Type u) (Localization (Submonoid.powers (f : R))) (P : Type u)) := by
  let Rf := CommRingCat.of (Localization (Submonoid.powers (f : R)))
  let a : R ⟶ Rf := CommRingCat.ofHom (algebraMap R _)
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
  exact (TensorProduct.AlgebraTensorModule.congr (R := (R : Type u)) eR
    (.refl (R : Type u) (P : Type u))).toModuleIso

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.6: on `D(f)` identified with `Spec(R_f)`, the associated sheaf
restricts to the sheaf of `M_f`. -/
noncomputable def restrictTildeAwayIso (f : R) (M : ModuleCat R) :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (f : R)))))).obj (tilde M) ≅
      tilde (ModuleCat.of (Localization.Away (f : R)) (LocalizedModule.Away (f : R) M)) := by
  let Rf := CommRingCat.of (Localization.Away (f : R))
  let a : R ⟶ Rf := CommRingCat.ofHom (algebraMap R _)
  let j := Spec.map a
  let _ : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway f
  let e : Scheme.Modules.restrictFunctor j ≅ Scheme.Modules.pullback j :=
    Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j)
  exact e.app (tilde M) ≪≫ (tildePullbackIso a).app M ≪≫
    (tilde.functor Rf).mapIso (awayExtensionIso f M ≪≫ (LocalizedModule.equivTensorProduct
      (Submonoid.powers (f : R)) M).symm.toModuleIso)

set_option backward.isDefEq.respectTransparency false in
private theorem awayExtensionIso_naturality (f : R) (φ : M ⟶ N) :
    (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap R (Localization (Submonoid.powers (f : R))))).hom).map φ ≫
        (awayExtensionIso f N).hom =
      (awayExtensionIso f M).hom ≫
        ModuleCat.ofHom (LinearMap.baseChangeHom (R : Type u) (Localization (Submonoid.powers (f : R)))
          (M : Type u) (N : Type u) φ.hom) := by
  apply ModuleCat.Hom.ext
  ext x
  refine TensorProduct.inductionOn x ?_ ?_
  · intro r m
    change (ConcreteCategory.hom
      ((ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap R (Localization (Submonoid.powers (f : R))))).hom).map φ ≫
        (awayExtensionIso f N).hom)) (r ⊗ₜ[R] m) =
      (ConcreteCategory.hom ((awayExtensionIso f M).hom ≫
        ModuleCat.ofHom (LinearMap.baseChangeHom (R : Type u) (Localization (Submonoid.powers (f : R)))
          (M : Type u) (N : Type u) φ.hom))) (r ⊗ₜ[R] m)
    simp [awayExtensionIso, ModuleCat.extendScalars, ModuleCat.ExtendScalars.map',
      ModuleCat.ExtendScalars.obj', LinearMap.baseChange_tmul,
      TensorProduct.AlgebraTensorModule.congr_tmul]
    rfl
  · intro x y hx hy
    rw [map_add, map_add, hx, hy]

private theorem equivTensorProduct_symm_natural {R : Type u} [CommRing R] {P Q : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (S : Submonoid R) (φ : P →ₗ[R] Q) :
    (LocalizedModule.equivTensorProduct S Q).symm.toLinearMap.comp
      (LinearMap.baseChange (Localization S) φ) =
    (LocalizedModule.map S φ).comp
      (LocalizedModule.equivTensorProduct S P).symm.toLinearMap := by
  ext r
  simp [AlgebraTensorModule.curry_apply, LinearMap.baseChange_tmul,
    LocalizedModule.equivTensorProduct_symm_apply_tmul_one]

set_option backward.isDefEq.respectTransparency false in
private theorem localizedTensorMap_naturality {R : Type u} [CommRing R] {P Q : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (S : Submonoid R) (φ : P →ₗ[R] Q) :
    (ModuleCat.ofHom (LinearMap.baseChangeHom R (Localization S) P Q φ) ≫
      ModuleCat.ofHom (LocalizedModule.equivTensorProduct S Q).symm.toLinearMap) =
    (ModuleCat.ofHom (LocalizedModule.equivTensorProduct S P).symm.toLinearMap ≫
      ModuleCat.ofHom (LocalizedModule.map S φ)) := by
  rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
  exact congrArg ModuleCat.ofHom (by
    simpa [LinearMap.baseChangeHom_apply] using equivTensorProduct_symm_natural S φ)

set_option backward.isDefEq.respectTransparency false in
private theorem awayTensorHom_naturality (f : R) (φ : M ⟶ N) :
    (ModuleCat.extendScalars (CommRingCat.ofHom (algebraMap R (Localization (Submonoid.powers (f : R))))).hom).map φ ≫
        (awayExtensionIso f N).hom ≫
        ModuleCat.ofHom (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R)) (N : Type u)).symm.toLinearMap =
      (awayExtensionIso f M).hom ≫
        ModuleCat.ofHom (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R)) (M : Type u)).symm.toLinearMap ≫
        ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom) := by
  calc
    _ = (awayExtensionIso f M).hom ≫
        ModuleCat.ofHom (LinearMap.baseChangeHom (R : Type u) (Localization (Submonoid.powers (f : R)))
          (M : Type u) (N : Type u) φ.hom) ≫
        ModuleCat.ofHom (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R))
          (N : Type u)).symm.toLinearMap := by
      exact congrArg (fun k => k ≫ ModuleCat.ofHom
        (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R))
          (N : Type u)).symm.toLinearMap)
        (awayExtensionIso_naturality f φ)
    _ = (awayExtensionIso f M).hom ≫
        (ModuleCat.ofHom (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R))
          (M : Type u)).symm.toLinearMap ≫
          ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
      exact congrArg (fun k => (awayExtensionIso f M).hom ≫ k)
        (localizedTensorMap_naturality (R := (R : Type u)) (P := (M : Type u))
          (Q := (N : Type u)) (Submonoid.powers (f : R)) φ.hom)
    _ = _ := by rfl

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting the associated sheaf of a module map to `D(f)` agrees with the
associated map of the localized module map. -/
theorem restrictTildeAwayIso_naturality (f : R) (φ : M ⟶ N) :
    (Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (f : R)))))).map (tilde.map φ) ≫
        (restrictTildeAwayIso f N).hom =
      (restrictTildeAwayIso f M).hom ≫
        (tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
          (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
  let Rf := CommRingCat.of (Localization.Away (f : R))
  let a : R ⟶ Rf := CommRingCat.ofHom (algebraMap R _)
  let j := Spec.map a
  let _ : IsOpenImmersion j := Scheme.isOpenImmersion_SpecMap_localizationAway f
  let e : Scheme.Modules.restrictFunctor j ≅ Scheme.Modules.pullback j :=
    Adjunction.leftAdjointUniq (Scheme.Modules.restrictAdjunction j)
      (Scheme.Modules.pullbackPushforwardAdjunction j)
  let t := tildePullbackIso a
  let q (P : ModuleCat R) :=
    (awayExtensionIso f P).hom ≫
      ModuleCat.ofHom (LocalizedModule.equivTensorProduct (Submonoid.powers (f : R))
        (P : Type u)).symm.toLinearMap
  have he := e.hom.naturality (tilde.map φ)
  have hp : (Scheme.Modules.pullback j).map (tilde.map φ) ≫ t.hom.app N =
      t.hom.app M ≫
        (ModuleCat.extendScalars a.hom ⋙ tilde.functor Rf).map φ := by
    simpa only [CategoryTheory.Functor.comp_map, AlgebraicGeometry.tilde.functor_map, j] using t.hom.naturality φ
  have hq := awayTensorHom_naturality f φ
  have hqMap :
      (ModuleCat.extendScalars a.hom ⋙ tilde.functor Rf).map φ ≫
          (tilde.functor Rf).map (q N) =
        (tilde.functor Rf).map (q M) ≫
          (tilde.functor Rf).map
            (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
    change (tilde.functor Rf).map
        ((ModuleCat.extendScalars a.hom).map φ) ≫
          (tilde.functor Rf).map (q N) = _
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    exact congrArg (tilde.functor Rf).map hq
  change (Scheme.Modules.restrictFunctor j).map (tilde.map φ) ≫ e.hom.app (tilde N) ≫
      t.hom.app N ≫ (tilde.functor Rf).map (q N) =
    e.hom.app (tilde M) ≫ t.hom.app M ≫ (tilde.functor Rf).map (q M) ≫
      (tilde.functor Rf).map
        (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom))
  calc
    _ = (e.hom.app (tilde M) ≫ (Scheme.Modules.pullback j).map (tilde.map φ)) ≫
        t.hom.app N ≫ (tilde.functor Rf).map (q N) := by
      rw [← Category.assoc, he]
    _ = e.hom.app (tilde M) ≫
        ((Scheme.Modules.pullback j).map (tilde.map φ) ≫ t.hom.app N) ≫
          (tilde.functor Rf).map (q N) := by
      simp only [Category.assoc]
    _ = e.hom.app (tilde M) ≫
        (t.hom.app M ≫
          (ModuleCat.extendScalars a.hom ⋙ tilde.functor Rf).map φ) ≫
          (tilde.functor Rf).map (q N) := by
      rw [hp]
    _ = (e.hom.app (tilde M) ≫ t.hom.app M) ≫
        (ModuleCat.extendScalars a.hom ⋙ tilde.functor Rf).map φ ≫
          (tilde.functor Rf).map (q N) := by
      simp only [Category.assoc]
    _ = (e.hom.app (tilde M) ≫ t.hom.app M) ≫
        (tilde.functor Rf).map (q M) ≫
          (tilde.functor Rf).map
            (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
      calc
        _ = (e.hom.app (tilde M) ≫ t.hom.app M) ≫
            ((ModuleCat.extendScalars a.hom ⋙ tilde.functor Rf).map φ ≫
              (tilde.functor Rf).map (q N)) := by simp only [Category.assoc]
        _ = (e.hom.app (tilde M) ≫ t.hom.app M) ≫
            ((tilde.functor Rf).map (q M) ≫
              (tilde.functor Rf).map
                (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom))) := by
          rw [hqMap]
        _ = _ := by simp only [Category.assoc]

end ProjectSinthome.EGAI.AssociatedSheaf
