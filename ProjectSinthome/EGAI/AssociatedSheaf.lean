module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Localization.Saturation
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Tactic.TFAE

/-!
EGA I (1960), Chap. I, §1.3, with the associated module sheaf represented by
mathlib's `AlgebraicGeometry.tilde` on `Spec R`.
-/

public section

namespace ProjectSinthome.EGAI.AssociatedSheaf

open AlgebraicGeometry AlgebraicGeometry.StructureSheaf
open scoped AlgebraicGeometry
open CategoryTheory
open TopologicalSpace

section Localizations

variable {R : Type*} [CommRing R]

/-- The six equivalent conditions in EGA I.1.3.2, in the order of the original. -/
theorem basicOpen_le_tfae (f g : R) : List.TFAE
    [g ∈ (Submonoid.powers f).saturation,
     (Submonoid.powers g).saturation ≤ (Submonoid.powers f).saturation,
     f ∈ (Ideal.span ({g} : Set R)).radical,
     (Ideal.span ({f} : Set R)).radical ≤ (Ideal.span ({g} : Set R)).radical,
     PrimeSpectrum.zeroLocus ({g} : Set R) ⊆ PrimeSpectrum.zeroLocus ({f} : Set R),
     PrimeSpectrum.basicOpen f ≤ PrimeSpectrum.basicOpen g] := by
  tfae_have 2 ↔ 1 := Submonoid.saturation_le_iff_le.trans Submonoid.powers_le
  tfae_have 1 ↔ 3 := by
    simp [Submonoid.mem_saturation_iff_exists_dvd, Submonoid.mem_powers_iff,
      Ideal.mem_radical_iff, Ideal.mem_span_singleton]
  tfae_have 4 ↔ 3 := Ideal.radical_le_radical_iff.trans (Ideal.span_singleton_le_iff_mem _)
  tfae_have 5 ↔ 3 := PrimeSpectrum.zeroLocus_subset_zeroLocus_singleton_iff g f
  tfae_have 6 ↔ 3 := PrimeSpectrum.basicOpen_le_basicOpen_iff f g
  tfae_finish

variable {M : Type*} [AddCommGroup M] [Module R M]

/-- EGA I.1.3.1: saturating the denominator submonoid preserves the localization map. -/
theorem isLocalizedModule_saturation (S : Submonoid R) :
    IsLocalizedModule S.saturation.toSubmonoid (LocalizedModule.mkLinearMap S M) :=
  IsLocalizedModule.of_exists_mul_mem S S.saturation.toSubmonoid
    Submonoid.le_toSubmonoid_saturation
    (fun s ↦ Submonoid.mem_saturation_iff'.mp s.property) _

private theorem powers_le_saturation_of_basicOpen_le {f g : R}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    Submonoid.powers f ≤ (Submonoid.powers g).saturation.toSubmonoid :=
  Submonoid.powers_le.mpr (((basicOpen_le_tfae g f).out 6 1).mp h)

/-- EGA I.1.3.3: `M_f → M_g` for `D(g) ⊆ D(f)`. -/
noncomputable def basicOpenLocalizationMap {f g : R}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    LocalizedModule (Submonoid.powers f) M →ₗ[R] LocalizedModule (Submonoid.powers g) M :=
  letI := isLocalizedModule_saturation (M := M) (Submonoid.powers g)
  IsLocalizedModule.liftOfLE _ _ (powers_le_saturation_of_basicOpen_le h)
    (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ M)

@[simp]
theorem basicOpenLocalizationMap_comp_mkLinearMap {f g : R}
    (h : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f) :
    (basicOpenLocalizationMap (M := M) h).comp (LocalizedModule.mkLinearMap _ M) =
      LocalizedModule.mkLinearMap _ M := by
  have := isLocalizedModule_saturation (M := M) (Submonoid.powers g)
  unfold basicOpenLocalizationMap
  exact IsLocalizedModule.liftOfLE_comp ..

/-- EGA I.1.3.3.1: the localization maps compose along inclusions. -/
theorem basicOpenLocalizationMap_comp {f g k : R}
    (hgf : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f)
    (hkg : PrimeSpectrum.basicOpen k ≤ PrimeSpectrum.basicOpen g) :
    (basicOpenLocalizationMap (M := M) hkg).comp (basicOpenLocalizationMap hgf) =
      basicOpenLocalizationMap (hkg.trans hgf) := by
  have := isLocalizedModule_saturation (M := M) (Submonoid.powers k)
  apply IsLocalizedModule.ext (Submonoid.powers f) (LocalizedModule.mkLinearMap _ M)
  · intro s
    exact IsLocalizedModule.map_units (LocalizedModule.mkLinearMap (Submonoid.powers k) M)
      ⟨s, powers_le_saturation_of_basicOpen_le (hkg.trans hgf) s.property⟩
  · rw [LinearMap.comp_assoc, basicOpenLocalizationMap_comp_mkLinearMap,
      basicOpenLocalizationMap_comp_mkLinearMap, basicOpenLocalizationMap_comp_mkLinearMap]

end Localizations

universe u
variable {R : CommRingCat.{u}} (M : ModuleCat R)

/-- EGA I.1.3.7: the canonical equivalence from `M_f` to sections of `M̃` on `D(f)`.
It extends `tilde.toOpen` by the localization universal property. -/
noncomputable def basicOpenSectionsIso (f : R) :
    LocalizedModule.Away (f : R) (M : Type u) ≃ₗ[R]
      ↑((modulesSpecToSheaf.obj (tilde M)).presheaf.obj
        (Opposite.op (PrimeSpectrum.basicOpen (f : R)))) :=
  IsLocalizedModule.iso (Submonoid.powers (f : R))
    (tilde.toOpen M (PrimeSpectrum.basicOpen (f : R))).hom

/-- The image of `m/s` is the section induced by `m`, divided by the scalar `s`. -/
theorem basicOpenSectionsIso_mk (f : R) (m : M) (s : Submonoid.powers (f : R)) :
    let toOpen := (tilde.toOpen M (PrimeSpectrum.basicOpen (f : R))).hom
    basicOpenSectionsIso M f (LocalizedModule.mk m s) =
      (IsLocalizedModule.map_units toOpen s).unit⁻¹.val (toOpen m) :=
  IsLocalizedModule.iso_apply_mk _ _ m s

/-- The canonical map sends `m/1` to the section induced by `m`. -/
theorem basicOpenSectionsIso_mk_one (f : R) (m : M) :
    basicOpenSectionsIso M f (LocalizedModule.mk m (1 : Submonoid.powers (f : R))) =
      (tilde.toOpen M (PrimeSpectrum.basicOpen (f : R))).hom m := by
  simp [basicOpenSectionsIso]

private theorem basicOpenSectionsIso_comp_mkLinearMap (f : R) :
    (basicOpenSectionsIso M f).toLinearMap.comp (LocalizedModule.mkLinearMap _ M) =
      (tilde.toOpen M (PrimeSpectrum.basicOpen (f : R))).hom := by
  ext m
  exact basicOpenSectionsIso_mk_one M f m

/-- The basic-open equivalences carry localization maps to sheaf restrictions. -/
theorem basicOpenSectionsIso_restrict {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    ((modulesSpecToSheaf.obj (tilde M)).presheaf.map (homOfLE h).op).hom.comp
        (basicOpenSectionsIso M f).toLinearMap =
      (basicOpenSectionsIso M g).toLinearMap.comp (basicOpenLocalizationMap h) := by
  have := IsLocalizedModule.of_exists_mul_mem (Submonoid.powers (g : R))
    (Submonoid.powers (g : R)).saturation.toSubmonoid Submonoid.le_toSubmonoid_saturation
    (fun s ↦ Submonoid.mem_saturation_iff'.mp s.property)
    (tilde.toOpen M (PrimeSpectrum.basicOpen (g : R))).hom
  apply IsLocalizedModule.ext (Submonoid.powers (f : R)) (LocalizedModule.mkLinearMap _ M)
  · intro s
    exact IsLocalizedModule.map_units (tilde.toOpen M (PrimeSpectrum.basicOpen (g : R))).hom
      ⟨s, powers_le_saturation_of_basicOpen_le h s.property⟩
  · erw [LinearMap.comp_assoc, basicOpenSectionsIso_comp_mkLinearMap, LinearMap.comp_assoc,
      basicOpenLocalizationMap_comp_mkLinearMap, basicOpenSectionsIso_comp_mkLinearMap]
    exact congrArg (fun map => map.hom) (tilde.toOpen_res M _ _ (homOfLE h))

/-- The ring specialization of EGA I.1.3.7 for the structure sheaf. -/
noncomputable def structureSheafBasicOpenIso (f : R) :
    Localization.Away (f : R) ≃ₐ[R]
      ↑((Spec.structureSheaf R).obj.obj (Opposite.op (PrimeSpectrum.basicOpen (f : R)))) :=
  IsLocalization.algEquiv (Submonoid.powers (f : R)) _ _

set_option backward.isDefEq.respectTransparency false in
/-- The standard basic-open section isomorphism is linear over the ring of
sections of the structure sheaf, with the usual action on fractions. -/
noncomputable def basicOpenSectionsLinearIso (f : R) :
    let U := PrimeSpectrum.basicOpen f
    letI : Module Γ(Spec R, U) (LocalizedModule.Away f M) :=
      LocalizedModule.moduleOfIsLocalization
    LocalizedModule.Away f M ≃ₗ[Γ(Spec R, U)] Γ((show (Spec R).Modules from tilde M), U) := by
  dsimp only
  let U := PrimeSpectrum.basicOpen f
  let T : CommRingCat := Γ(Spec R, U)
  letI : Module T (LocalizedModule.Away f M) :=
    LocalizedModule.moduleOfIsLocalization
  have : IsScalarTower R T (LocalizedModule.Away f M) := by
    apply IsScalarTower.of_algebraMap_smul
    intro r z
    induction z using LocalizedModule.induction_on with
    | _ m s =>
      rw [← IsLocalization.mk'_one (M := Submonoid.powers (f : R)),
        LocalizedModule.mk'_smul_mk, one_mul, LocalizedModule.smul'_mk]
  let N := Γ((show (Spec R).Modules from tilde M), U)
  let e : LocalizedModule.Away f M ≃ₗ[R] N := basicOpenSectionsIso M f
  exact e.extendScalarsOfIsLocalization (Submonoid.powers (f : R)) T

/-- The module stalk is canonically the localization at its prime. -/
noncomputable def moduleStalkIso (x : PrimeSpectrum.Top (R : Type u)) :
    LocalizedModule x.asIdeal.primeCompl (M : Type u) ≃ₗ[R]
      ↑((tilde M).presheaf.stalk x) :=
  IsLocalizedModule.iso x.asIdeal.primeCompl
    (tilde.toStalk M x).hom

/-- The stalk identification sends a denominator-one fraction to the germ of
the original module element, the denominator-one case of EGA (1.3.4.1). -/
theorem moduleStalkIso_mk (x : PrimeSpectrum.Top (R : Type u)) (m : M) :
    moduleStalkIso M x (LocalizedModule.mk m
      (1 : x.asIdeal.primeCompl)) = (tilde.toStalk M x).hom m := by
  simp [moduleStalkIso]

/-- EGA I.1.3.4.1, fraction form: under the canonical stalk-localization
identification, the fraction `m/s` is the germ of `m` divided by the germ of `s`. -/
theorem moduleStalkIso_fraction (x : PrimeSpectrum.Top (R : Type u))
    (m : M) (s : x.asIdeal.primeCompl) :
    moduleStalkIso M x (LocalizedModule.mk m s) =
      (IsLocalizedModule.map_units (tilde.toStalk M x).hom s).unit⁻¹.val
        ((tilde.toStalk M x).hom m) := by
  exact IsLocalizedModule.iso_apply_mk x.asIdeal.primeCompl (tilde.toStalk M x).hom m s

end ProjectSinthome.EGAI.AssociatedSheaf
