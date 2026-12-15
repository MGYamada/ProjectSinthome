module

public import ProjectSinthome.EGAI.AssociatedSheaf
public import Mathlib.RingTheory.Support

/-! Evaluation on basic opens, stalk localization, and support in EGA I.1.3.4–5. -/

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

section Naturality

variable {R : CommRingCat.{u}} {M N : ModuleCat R}

set_option backward.isDefEq.respectTransparency false in
/-- The identification of basic-open sections with localizations commutes with a
map of modules. -/
theorem basicOpenSectionsIso_natural (a : M ⟶ N) (f : R)
    (z : LocalizedModule.Away (f : R) M) :
    (tilde.map a).val.app (op (PrimeSpectrum.basicOpen f)) (basicOpenSectionsIso M f z) =
      basicOpenSectionsIso N f (IsLocalizedModule.map (Submonoid.powers (f : R))
        (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) a.hom z) := by
  let U := PrimeSpectrum.basicOpen (f : R)
  let aU := ((modulesSpecToSheaf.map (tilde.map a)).hom.app (op U)).hom
  let S := Submonoid.powers (f : R)
  let ℓ := IsLocalizedModule.map S (LocalizedModule.mkLinearMap S M)
    (LocalizedModule.mkLinearMap S N) a.hom
  have he : aU.comp (basicOpenSectionsIso M f).toLinearMap =
      (basicOpenSectionsIso N f).toLinearMap.comp ℓ := by
    apply IsLocalizedModule.ext S (LocalizedModule.mkLinearMap S M)
    · exact IsLocalizedModule.map_units (tilde.toOpen N U).hom
    · apply LinearMap.ext
      intro m
      change aU (basicOpenSectionsIso M f (LocalizedModule.mk m (1 : S))) =
        basicOpenSectionsIso N f (ℓ (LocalizedModule.mkLinearMap S M m))
      rw [basicOpenSectionsIso_mk_one, show ℓ (LocalizedModule.mkLinearMap S M m) =
        LocalizedModule.mk (a.hom m) (1 : S) from IsLocalizedModule.map_apply S _ _ a.hom m,
        basicOpenSectionsIso_mk_one]
      exact congrArg (fun k : M ⟶ _ => k.hom m) (tilde.toOpen_map_app a U)
  exact DFunLike.congr_fun he z

set_option backward.isDefEq.respectTransparency false in
private theorem germ_fraction (M : ModuleCat R) (x : PrimeSpectrum.Top R)
    (m : M) (s : x.asIdeal.primeCompl) :
    let U := PrimeSpectrum.basicOpen (s : R)
    let d : Submonoid.powers (s : R) := ⟨s, ⟨1, pow_one _⟩⟩
    TopCat.Presheaf.germ (tilde M).presheaf U x s.2
      (basicOpenSectionsIso M (s : R) (LocalizedModule.mk m d)) =
        moduleStalkIso M x (LocalizedModule.mk m s) := by
  dsimp only
  rw [basicOpenSectionsIso_germ M (s : R) x s.2]
  congr 1
  unfold LocalizedModule.liftOfLE
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.liftOfLE_mk', ← IsLocalizedModule.mk_eq_mk']

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.5. The map on stalks induced by a module homomorphism is
the canonical localized module map. -/
theorem moduleStalkIso_natural (a : M ⟶ N) (x : PrimeSpectrum.Top R)
    (z : LocalizedModule x.asIdeal.primeCompl M) :
    (TopCat.Presheaf.stalkFunctor _ x).map (Scheme.Modules.toPresheaf (Spec R) |>.map (tilde.map a))
      (moduleStalkIso M x z) =
      moduleStalkIso N x (IsLocalizedModule.map x.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ N) a.hom z) := by
  induction z using LocalizedModule.induction_on with
  | _ m s =>
    rw [← germ_fraction M x m s]
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change TopCat.Presheaf.germ (tilde N).presheaf _ x s.2
      ((tilde.map a).val.app _ (basicOpenSectionsIso M (s : R) (LocalizedModule.mk m _))) = _
    rw [basicOpenSectionsIso_natural]
    simp only [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk']
    simp only [← IsLocalizedModule.mk_eq_mk']
    exact germ_fraction N x (a.hom m) s

/-- The support of an associated sheaf, defined by its nonzero stalks, is
the support of the module. -/
theorem tilde_stalk_nontrivial_iff_mem_support (x : PrimeSpectrum.Top R) :
    Nontrivial ↑((tilde M).presheaf.stalk x) ↔ x ∈ Module.support R M := by
  rw [Module.mem_support_iff, ← not_subsingleton_iff_nontrivial, ← not_subsingleton_iff_nontrivial]
  exact not_congr ((moduleStalkIso M x).toEquiv.subsingleton_congr.symm)

end Naturality

end ProjectSinthome.EGAI.AssociatedSheaf
