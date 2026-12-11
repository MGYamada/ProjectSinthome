module

public import ProjectSinthome.EGAI.AssociatedSheaf

/-! Evaluation on basic opens and stalk localization in EGA I.1.3.4. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.StructureSheaf

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : CommRingCat.{u}} (M : ModuleCat R)

/-- Evaluation of the locally fractional section at a prime of its domain. -/
noncomputable def evaluateSectionAtPrime (U : (Spec R).Opens) (x : PrimeSpectrum.Top R) (hx : x ∈ U) :
    ↑((modulesSpecToSheaf.obj (tilde M)).presheaf.obj (op U)) →ₗ[R]
      LocalizedModule x.asIdeal.primeCompl M :=
  letI evaluation : (structurePresheafInModuleCat R M).obj (op U) →ₗ[R]
      LocalizedModule x.asIdeal.primeCompl M :=
    { toFun s := s.val ⟨x, hx⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  evaluation.comp ((tilde.modulesSpecToSheafIso M).hom.app (op U)).hom

/-- EGA I.1.3.4.1, evaluation of the section corresponding to an element of `M_f`
agrees with the canonical map `M_f → M_x` for `x ∈ D(f)`. -/
theorem basicOpenSectionsIso_evaluate (f : R) (x : PrimeSpectrum.Top R)
    (hx : x ∈ PrimeSpectrum.basicOpen (f : R)) (z : LocalizedModule.Away (f : R) M) :
    evaluateSectionAtPrime M (PrimeSpectrum.basicOpen (f : R)) x hx
      (basicOpenSectionsIso M f z) =
      LocalizedModule.liftOfLE (Submonoid.powers (f : R)) x.asIdeal.primeCompl
        (Submonoid.powers_le.mpr hx) z := by
  let h : Submonoid.powers (f : R) ≤ x.asIdeal.primeCompl := Submonoid.powers_le.mpr hx
  have he : (evaluateSectionAtPrime M (PrimeSpectrum.basicOpen (f : R)) x hx).comp
      (basicOpenSectionsIso M f).toLinearMap = LocalizedModule.liftOfLE (Submonoid.powers (f : R)) x.asIdeal.primeCompl h := by
    apply IsLocalizedModule.ext (Submonoid.powers (f : R)) (LocalizedModule.mkLinearMap _ M)
    · intro s
      exact IsLocalizedModule.map_units (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M)
        ⟨s, h s.property⟩
    · ext m
      change evaluateSectionAtPrime M (PrimeSpectrum.basicOpen (f : R)) x hx
        (basicOpenSectionsIso M f (LocalizedModule.mk m 1)) =
          LocalizedModule.liftOfLE (Submonoid.powers (f : R)) x.asIdeal.primeCompl h (LocalizedModule.mk m 1)
      rw [basicOpenSectionsIso_mk_one]
      change _ = LocalizedModule.liftOfLE (Submonoid.powers (f : R)) x.asIdeal.primeCompl h (LocalizedModule.mkLinearMap _ M m)
      rw [IsLocalizedModule.liftOfLE_apply]
      rfl
  exact DFunLike.congr_fun he z

set_option backward.isDefEq.respectTransparency false in
private noncomputable def germLinearMap (U : (Spec R).Opens)
    (x : PrimeSpectrum.Top R) (hx : x ∈ U) :
    ↑((modulesSpecToSheaf.obj (tilde M)).presheaf.obj (op U)) →ₗ[R]
      ↑((tilde M).presheaf.stalk x) :=
  let P := moduleStructurePresheaf R M
  let germ : (structurePresheafInModuleCat R M).obj (op U) →ₗ[R] ↑(TopCat.Presheaf.stalk P.presheaf x) :=
    { __ := (TopCat.Presheaf.germ P.presheaf U x hx).hom
      map_smul' := fun r m => by
        change TopCat.Presheaf.germ P.presheaf U x hx (r • m) =
          StructureSheaf.toStalk R x r • TopCat.Presheaf.germ P.presheaf U x hx m
        rw [← StructureSheaf.algebraMap_germ_apply U x hx]
        let s : (structureSheafInType R M).obj.obj (op U) := m
        exact (congrArg (TopCat.Presheaf.germ P.presheaf U x hx)
          (IsScalarTower.algebraMap_smul ((structureSheafInType R R).obj.obj (op U)) r s).symm).trans
          (P.germ_smul x U hx _ m) }
  germ.comp ((tilde.modulesSpecToSheafIso M).hom.app (op U)).hom

set_option backward.isDefEq.respectTransparency false in
private theorem germLinearMap_toOpen (U : (Spec R).Opens)
    (x : PrimeSpectrum.Top R) (hx : x ∈ U) (m : M) :
    germLinearMap M U x hx ((tilde.toOpen M U).hom m) = (tilde.toStalk M x).hom m := by
  let P := moduleStructurePresheaf R M
  let i : U ⟶ ⊤ := homOfLE le_top
  change TopCat.Presheaf.germ P.presheaf U x hx
      (((tilde.modulesSpecToSheafIso M).hom.app (op U)).hom ((tilde.toOpen M U).hom m)) =
      StructureSheaf.toStalkₗ R M x m
  have ht : tilde.toOpen M U ≫ (tilde.modulesSpecToSheafIso M).hom.app (op U) =
      ModuleCat.ofHom (StructureSheaf.toOpenₗ R M U) := by
    simp [tilde.toOpen]
    exact Category.comp_id _
  rw [show ((tilde.modulesSpecToSheafIso M).hom.app (op U)).hom ((tilde.toOpen M U).hom m) =
      StructureSheaf.toOpenₗ R M U m from congrArg (fun g => g.hom m) ht]
  change TopCat.Presheaf.germ P.presheaf U x hx (StructureSheaf.toOpenₗ R M U m) =
    TopCat.Presheaf.germ P.presheaf ⊤ x (by simp) (StructureSheaf.toOpenₗ R M ⊤ m)
  rw [← TopCat.Presheaf.germ_res_apply P.presheaf i x hx]
  rfl

set_option backward.isDefEq.respectTransparency false in

/-- EGA I.1.3.4.1, the germ of a basic-open section agrees with the canonical
localization map from the basic open to the stalk. -/
theorem basicOpenSectionsIso_germ (f : R) (x : PrimeSpectrum.Top R)
    (hx : x ∈ PrimeSpectrum.basicOpen (f : R)) (z : LocalizedModule.Away (f : R) M) :
    let U := PrimeSpectrum.basicOpen (f : R)
    TopCat.Presheaf.germ (tilde M).presheaf U x hx (basicOpenSectionsIso M f z) =
      moduleStalkIso M x (LocalizedModule.liftOfLE (Submonoid.powers (f : R))
        x.asIdeal.primeCompl (Submonoid.powers_le.mpr hx) z) := by
  let U := PrimeSpectrum.basicOpen (f : R)
  let h : Submonoid.powers (f : R) ≤ x.asIdeal.primeCompl := Submonoid.powers_le.mpr hx
  have he : (germLinearMap M U x hx).comp (basicOpenSectionsIso M f).toLinearMap =
      (moduleStalkIso M x).toLinearMap.comp (LocalizedModule.liftOfLE _ _ h) := by
    apply IsLocalizedModule.ext (Submonoid.powers (f : R)) (LocalizedModule.mkLinearMap _ M)
    · intro s
      exact IsLocalizedModule.map_units (tilde.toStalk M x).hom ⟨s, h s.property⟩
    · ext m
      change germLinearMap M U x hx (basicOpenSectionsIso M f (LocalizedModule.mk m 1)) = _
      rw [basicOpenSectionsIso_mk_one, germLinearMap_toOpen]
      change _ = moduleStalkIso M x
        (LocalizedModule.liftOfLE _ _ h (LocalizedModule.mkLinearMap _ M m))
      rw [IsLocalizedModule.liftOfLE_apply]
      exact (moduleStalkIso_mk M x m).symm
  change germLinearMap M U x hx (basicOpenSectionsIso M f z) = _
  exact DFunLike.congr_fun he z

end ProjectSinthome.EGAI.AssociatedSheaf
