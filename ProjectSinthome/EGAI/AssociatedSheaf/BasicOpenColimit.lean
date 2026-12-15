module

public import ProjectSinthome.EGAI.AssociatedSheaf
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered

/-! Principal-localization colimits in EGA I.1.3.3. -/

public section

open CategoryTheory CategoryTheory.Limits PrimeSpectrum

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : Type u} [CommRing R]

/-- Elements defining basic neighborhoods of x, directed by reverse inclusion of the opens. -/
@[expose]
def BasicNeighborhood (x : PrimeSpectrum R) := ↥x.asIdeal.primeCompl

instance {x : PrimeSpectrum R} : Preorder (BasicNeighborhood x) :=
  Preorder.lift fun f => OrderDual.toDual (basicOpen (show x.asIdeal.primeCompl from f).val)

private abbrev BasicNeighborhood.element {x : PrimeSpectrum R} (f : BasicNeighborhood x) : R :=
  (show x.asIdeal.primeCompl from f).val

instance {x : PrimeSpectrum R} : Nonempty (BasicNeighborhood x) :=
  ⟨show x.asIdeal.primeCompl from 1⟩

instance {x : PrimeSpectrum R} : IsDirectedOrder (BasicNeighborhood x) where
  directed f g :=
    ⟨show x.asIdeal.primeCompl from
      (show x.asIdeal.primeCompl from f) * (show x.asIdeal.primeCompl from g),
      basicOpen_mul_le_left _ _, basicOpen_mul_le_right _ _⟩

section Modules

variable (M : ModuleCat R) (x : PrimeSpectrum R)

private theorem basicOpenLocalizationMap_id (f : R) :
    basicOpenLocalizationMap (M := M) (f := f) (g := f) le_rfl = LinearMap.id := by
  apply IsLocalizedModule.ext (Submonoid.powers f) (LocalizedModule.mkLinearMap _ M)
    (IsLocalizedModule.map_units (LocalizedModule.mkLinearMap _ M))
  rw [basicOpenLocalizationMap_comp_mkLinearMap, LinearMap.id_comp]

/-- The diagram of localizations on basic neighborhoods. -/
noncomputable def basicNeighborhoodDiagram : BasicNeighborhood x ⥤ ModuleCat R where
  obj f := ModuleCat.of R (LocalizedModule.Away f.element M)
  map f := ModuleCat.ofHom (basicOpenLocalizationMap (M := M)
    (show basicOpen _ ≤ basicOpen _ from leOfHom f))
  map_id f := by
    apply ModuleCat.hom_ext
    exact basicOpenLocalizationMap_id M f.element
  map_comp f g := by
    apply ModuleCat.hom_ext
    exact (basicOpenLocalizationMap_comp (M := M) (leOfHom f) (leOfHom g)).symm

private noncomputable abbrev primeLeg (f : BasicNeighborhood x) :=
  LocalizedModule.liftOfLE (Submonoid.powers f.element) x.asIdeal.primeCompl
    (Submonoid.powers_le.mpr (show x.asIdeal.primeCompl from f).property) (M := M)

/-- The maps to the prime localization give the canonical cocone at x. -/
noncomputable def basicNeighborhoodCocone : Cocone (basicNeighborhoodDiagram M x) where
  pt := ModuleCat.of R (LocalizedModule x.asIdeal.primeCompl M)
  ι :=
    { app := fun f => ModuleCat.ofHom (primeLeg M x f)
      naturality := by
        intro f g u
        apply ModuleCat.hom_ext
        change (primeLeg M x g).comp (basicOpenLocalizationMap (M := M) (leOfHom u)) =
          primeLeg M x f
        let S := Submonoid.powers f.element
        apply IsLocalizedModule.ext S (LocalizedModule.mkLinearMap S M)
        · intro s
          exact IsLocalizedModule.map_units (LocalizedModule.mkLinearMap x.asIdeal.primeCompl M)
            ⟨s, (Submonoid.powers_le.mpr
              (show x.asIdeal.primeCompl from f).property : S ≤ _) s.property⟩
        · rw [LinearMap.comp_assoc, basicOpenLocalizationMap_comp_mkLinearMap,
            IsLocalizedModule.liftOfLE_comp, IsLocalizedModule.liftOfLE_comp] }

private theorem basicNeighborhood_eventually_zero (f : BasicNeighborhood x)
    (y : LocalizedModule.Away f.element M) (h : primeLeg M x f y = 0) :
    ∃ (j : BasicNeighborhood x) (a : f ⟶ j), (basicNeighborhoodDiagram M x).map a y = 0 := by
  induction y using LocalizedModule.induction_on with
  | _ m s =>
    let S := Submonoid.powers f.element
    let P := x.asIdeal.primeCompl
    have hs : (s : R) • LocalizedModule.mk m s = LocalizedModule.mkLinearMap S M m := by
      rw [LocalizedModule.smul'_mk]
      exact LocalizedModule.mk_cancel s m
    have hm : LocalizedModule.mkLinearMap P M m = 0 := by
      change _ = 0
      have he := congrArg (primeLeg M x f) hs
      change primeLeg M x f ((s : R) • LocalizedModule.mk m s) =
        IsLocalizedModule.liftOfLE S P _ (LocalizedModule.mkLinearMap S M)
          (LocalizedModule.mkLinearMap P M) (LocalizedModule.mkLinearMap S M m) at he
      rw [map_smul, h, smul_zero, IsLocalizedModule.liftOfLE_apply] at he
      exact he.symm
    obtain ⟨t, ht⟩ := (IsLocalizedModule.eq_zero_iff P (LocalizedModule.mkLinearMap P M)).mp hm
    let j : BasicNeighborhood x := (show P from f) * t
    have hjf : basicOpen j.element ≤ basicOpen f.element := basicOpen_mul_le_left _ _
    have hjt : basicOpen j.element ≤ basicOpen (t : R) := basicOpen_mul_le_right _ _
    let a : f ⟶ j := homOfLE hjf
    let Q := Submonoid.powers j.element
    let k := basicOpenLocalizationMap (M := M) hjf
    have hQ := isLocalizedModule_saturation (M := M) Q
    have hsQ : (s : R) ∈ Q.saturation :=
      (Submonoid.powers_le.mpr (((basicOpen_le_tfae j.element f.element).out 6 1).mp hjf) :
        S ≤ Q.saturation.toSubmonoid) s.property
    have htQ : (t : R) ∈ Q.saturation :=
      ((basicOpen_le_tfae j.element (t : R)).out 6 1).mp hjt
    have hinj (b : R) (hb : b ∈ Q.saturation) :
        Function.Injective (fun z : LocalizedModule Q M => b • z) :=
      ((Module.End.isUnit_iff _).mp
        (hQ.map_units (f := LocalizedModule.mkLinearMap Q M) ⟨b, hb⟩)).1
    have hmk : LocalizedModule.mkLinearMap Q M m = 0 := by
      apply hinj (t : R) htQ
      change (t : R) • LocalizedModule.mkLinearMap Q M m = (t : R) • 0
      rw [smul_zero, ← map_smul]
      exact (congrArg (fun w : M => LocalizedModule.mkLinearMap Q M w) ht).trans (map_zero _)
    refine ⟨j, a, ?_⟩
    change k (LocalizedModule.mk m s) = 0
    apply hinj (s : R) hsQ
    change (s : R) • k (LocalizedModule.mk m s) = (s : R) • 0
    rw [smul_zero, ← k.map_smul, hs]
    exact (DFunLike.congr_fun (basicOpenLocalizationMap_comp_mkLinearMap (M := M) hjf) m).trans hmk

set_option maxHeartbeats 500000 in
/-- EGA I.1.3.3. The prime localization is the filtered colimit over the basic
neighborhoods, with its standard maps from the principal localizations. -/
noncomputable def basicNeighborhoodCoconeIsColimit : IsColimit (basicNeighborhoodCocone M x) := by
  apply isColimitOfReflects (CategoryTheory.forget (ModuleCat R))
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    induction z using LocalizedModule.induction_on with
    | _ m s =>
      let f : BasicNeighborhood x := s
      let d : Submonoid.powers f.element := ⟨s.val, ⟨1, pow_one _⟩⟩
      refine ⟨f, LocalizedModule.mk m d, ?_⟩
      change LocalizedModule.mk m s = primeLeg M x f (LocalizedModule.mk m d)
      change _ = IsLocalizedModule.liftOfLE (Submonoid.powers f.element) x.asIdeal.primeCompl _
        (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mkLinearMap _ M) (LocalizedModule.mk m d)
      rw [IsLocalizedModule.mk_eq_mk' d m, IsLocalizedModule.liftOfLE_mk', ← IsLocalizedModule.mk_eq_mk']
  · intro f y z hyz
    let A := LocalizedModule.Away f.element M
    let y' : A := y
    let z' : A := z
    change primeLeg M x f y' = primeLeg M x f z' at hyz
    have hz : primeLeg M x f (y' - z') = 0 := by rw [map_sub, hyz, sub_self]
    obtain ⟨j, a, ha⟩ := basicNeighborhood_eventually_zero M x f (y' - z') hz
    exact ⟨j, a, sub_eq_zero.mp ((((basicNeighborhoodDiagram M x).map a).hom.map_sub y' z').symm.trans ha)⟩

end Modules

section Rings

/-- The canonical ring homomorphism A_f → A_g when D(g) is contained in D(f). -/
noncomputable def basicOpenRingMap {f g : R} (h : basicOpen g ≤ basicOpen f) :
    Localization.Away f →+* Localization.Away g :=
  IsLocalization.Away.lift f <| (IsLocalization.mem_saturation_iff_isUnit_algebraMap
    (Submonoid.powers g) (Localization.Away g)).mp (((basicOpen_le_tfae g f).out 6 1).mp h)

@[simp]
theorem basicOpenRingMap_algebraMap {f g : R} (h : basicOpen g ≤ basicOpen f) (r : R) :
    basicOpenRingMap h (algebraMap R (Localization.Away f) r) =
      algebraMap R (Localization.Away g) r :=
  IsLocalization.Away.lift_eq _ _ _

variable (x : PrimeSpectrum R)

/-- The diagram of principal localizations over the basic neighborhoods of x. -/
noncomputable def basicNeighborhoodRingDiagram : BasicNeighborhood x ⥤ CommRingCat where
  obj f := CommRingCat.of (Localization.Away f.element)
  map a := CommRingCat.ofHom (basicOpenRingMap (leOfHom a))
  map_id f := by
    apply CommRingCat.hom_ext
    apply IsLocalization.ringHom_ext (Submonoid.powers f.element)
    ext r
    exact basicOpenRingMap_algebraMap le_rfl r
  map_comp {i j k} f g := by
    let hf : basicOpen j.element ≤ basicOpen i.element := leOfHom f
    let hg : basicOpen k.element ≤ basicOpen j.element := leOfHom g
    apply CommRingCat.hom_ext
    change basicOpenRingMap (hg.trans hf) = (basicOpenRingMap hg).comp (basicOpenRingMap hf)
    apply IsLocalization.ringHom_ext (Submonoid.powers i.element)
    ext r
    change basicOpenRingMap (hg.trans hf) (algebraMap R _ r) =
      basicOpenRingMap hg (basicOpenRingMap hf (algebraMap R _ r))
    simp only [basicOpenRingMap_algebraMap]

private noncomputable def neighborhoodRingLeg (f : BasicNeighborhood x) :
    Localization.Away f.element →+* Localization.AtPrime x.asIdeal :=
  IsLocalization.map (M := Submonoid.powers f.element) (T := x.asIdeal.primeCompl)
    (Localization.AtPrime x.asIdeal) (RingHom.id R) <| by
      exact Submonoid.powers_le.mpr (show x.asIdeal.primeCompl from f).property

private theorem neighborhoodRingLeg_algebraMap (f : BasicNeighborhood x) (r : R) :
    neighborhoodRingLeg x f (algebraMap R (Localization.Away f.element) r) =
      algebraMap R (Localization.AtPrime x.asIdeal) r :=
  IsLocalization.map_eq _ r

/-- The canonical cocone from the basic localizations to the prime localization. -/
noncomputable def basicNeighborhoodRingCocone : Cocone (basicNeighborhoodRingDiagram x) where
  pt := CommRingCat.of (Localization.AtPrime x.asIdeal)
  ι :=
    { app := fun f => CommRingCat.ofHom (neighborhoodRingLeg x f)
      naturality := by
        intro f g a
        apply CommRingCat.hom_ext
        change (neighborhoodRingLeg x g).comp (basicOpenRingMap (leOfHom a)) =
          neighborhoodRingLeg x f
        apply IsLocalization.ringHom_ext (.powers f.element)
        ext r
        change neighborhoodRingLeg x g (basicOpenRingMap (leOfHom a) (algebraMap R _ r)) =
          neighborhoodRingLeg x f (algebraMap R _ r)
        rw [basicOpenRingMap_algebraMap, neighborhoodRingLeg_algebraMap,
          neighborhoodRingLeg_algebraMap] }

private theorem neighborhoodRingLeg_eventually_zero (f : BasicNeighborhood x)
    (z : Localization.Away f.element) (hz : neighborhoodRingLeg x f z = 0) :
    ∃ (j : BasicNeighborhood x) (a : f ⟶ j), (basicNeighborhoodRingDiagram x).map a z = 0 := by
  obtain ⟨⟨m, s⟩, hs⟩ := IsLocalization.surj (Submonoid.powers f.element) z
  change z * algebraMap R (Localization.Away f.element) s = algebraMap R _ m at hs
  have hm : algebraMap R (Localization.AtPrime x.asIdeal) m = 0 := by
    have he := congrArg (neighborhoodRingLeg x f) hs
    rw [map_mul, neighborhoodRingLeg_algebraMap, neighborhoodRingLeg_algebraMap, hz, zero_mul] at he
    exact he.symm
  obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal) m).mp hm
  let j : BasicNeighborhood x := (show x.asIdeal.primeCompl from f) * t
  have hjf : basicOpen j.element ≤ basicOpen f.element := basicOpen_mul_le_left _ _
  have hjt : basicOpen j.element ≤ basicOpen (t : R) := basicOpen_mul_le_right _ _
  have hQ (a : R) (ha : a ∈ (Submonoid.powers j.element).saturation) :
      IsUnit (algebraMap R (Localization.Away j.element) a) :=
    (IsLocalization.mem_saturation_iff_isUnit_algebraMap _ _).mp ha
  have hsQ : (s : R) ∈ (Submonoid.powers j.element).saturation :=
    (Submonoid.powers_le.mpr (((basicOpen_le_tfae j.element f.element).out 6 1).mp hjf) :
      Submonoid.powers f.element ≤ (Submonoid.powers j.element).saturation.toSubmonoid) s.property
  have htQ : (t : R) ∈ (Submonoid.powers j.element).saturation :=
    ((basicOpen_le_tfae j.element (t : R)).out 6 1).mp hjt
  have hzm : algebraMap R (Localization.Away j.element) m = 0 := by
    have he := congrArg (algebraMap R (Localization.Away j.element)) ht
    rw [map_mul, map_zero] at he
    exact (hQ t htQ).mul_left_cancel (he.trans (mul_zero _).symm)
  have he := congrArg (basicOpenRingMap hjf) hs
  rw [map_mul, basicOpenRingMap_algebraMap, basicOpenRingMap_algebraMap, hzm] at he
  exact ⟨j, homOfLE hjf, (hQ s hsQ).mul_right_cancel (he.trans (zero_mul _).symm)⟩

set_option maxHeartbeats 500000 in
/-- EGA I.1.3.3. The local ring at a prime is the filtered colimit of the rings
on its principal neighborhoods. -/
noncomputable def basicNeighborhoodRingCoconeIsColimit :
    IsColimit (basicNeighborhoodRingCocone x) := by
  let I := basicNeighborhoodRingDiagram x
  have : ReflectsColimit I (CategoryTheory.forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  apply isColimitOfReflects (CategoryTheory.forget CommRingCat.{u})
  apply Types.FilteredColimit.isColimitOf'
  · intro z
    let z' : Localization.AtPrime x.asIdeal := z
    obtain ⟨⟨m, s⟩, hz⟩ := IsLocalization.surj x.asIdeal.primeCompl z'
    let f : BasicNeighborhood x := s
    let d : Submonoid.powers f.element := ⟨s.val, ⟨1, pow_one _⟩⟩
    refine ⟨f, IsLocalization.mk' (Localization.Away f.element) m d, ?_⟩
    change z' = neighborhoodRingLeg x f (IsLocalization.mk' _ m d)
    rw [neighborhoodRingLeg, IsLocalization.map_mk', RingHom.id_apply]
    exact IsLocalization.eq_mk'_iff_mul_eq.mpr hz
  · intro f y z h
    let y' : Localization.Away f.element := y
    let z' : Localization.Away f.element := z
    change neighborhoodRingLeg x f y' = neighborhoodRingLeg x f z' at h
    have h' : neighborhoodRingLeg x f (y' - z') = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨j, a, ha⟩ := neighborhoodRingLeg_eventually_zero x f (y' - z') h'
    refine ⟨j, a, sub_eq_zero.mp ?_⟩
    exact ((basicNeighborhoodRingDiagram x).map a).hom.map_sub y' z' ▸ ha

end Rings

end ProjectSinthome.EGAI.AssociatedSheaf
