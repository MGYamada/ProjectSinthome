module

public import ProjectSinthome.EGAI.AssociatedSheaf.Hom
public import ProjectSinthome.EGAI.AssociatedSheaf.Stalks

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option linter.style.haveILetI false

public section

open AlgebraicGeometry CategoryTheory TensorProduct
open ProjectSinthome.EGAI.QuasicoherentFunctoriality

namespace ProjectSinthome.EGAI.AssociatedSheaf

universe u
variable {R : CommRingCat.{u}}
variable (M N : ModuleCat.{u} R)

/-- The open subscheme on a principal open. -/
noncomputable abbrev basicOpenScheme (r : R) : Scheme :=
  Scheme.Opens.toScheme (X := Spec R) (PrimeSpectrum.basicOpen (r : R))

/-- The affine chart of a principal open. -/
noncomputable abbrev basicOpenSpec (r : R) : Scheme :=
  Spec (CommRingCat.of (Localization.Away (r : R)))

/-- The localization morphism from the affine chart into the original spectrum. -/
noncomputable abbrev basicOpenMap (r : R) : Scheme.Hom (basicOpenSpec r) (Spec R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (r : R))))

noncomputable def basicOpenSubschemeInclusion {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    basicOpenScheme g ⟶ basicOpenScheme f :=
  (Scheme.Opens.isoOfLE h).inv ≫
    Scheme.Opens.ι ((TopologicalSpace.Opens.map
      (Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen (f : R))).base).obj
      (PrimeSpectrum.basicOpen (g : R)))

noncomputable def basicOpenLocalizationSpecMap {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    basicOpenSpec g ⟶ basicOpenSpec f :=
  (basicOpenIsoSpecAway (g : R)).inv ≫ basicOpenSubschemeInclusion h ≫
    (basicOpenIsoSpecAway (f : R)).hom

theorem basicOpenSubschemeInclusion_comp_ι {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    basicOpenSubschemeInclusion h ≫ Scheme.Opens.ι
      (X := Spec R) (PrimeSpectrum.basicOpen (f : R)) =
      Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen (g : R)) := by
  simp [basicOpenSubschemeInclusion]

theorem basicOpenLocalizationSpecMap_comp {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    basicOpenLocalizationSpecMap h ≫ basicOpenMap f = basicOpenMap g := by
  calc
    basicOpenLocalizationSpecMap h ≫ basicOpenMap f =
        (basicOpenIsoSpecAway (g : R)).inv ≫
          Scheme.Opens.ι (X := Spec R) (PrimeSpectrum.basicOpen (g : R)) := by
      simp only [basicOpenLocalizationSpecMap, Category.assoc,
        basicOpenIsoSpecAway_hom_SpecMap, basicOpenSubschemeInclusion_comp_ι]
    _ = basicOpenMap g := by
      simp [basicOpenMap, ← basicOpenIsoSpecAway_hom_SpecMap]

instance basicOpenSubschemeInclusion_isOpenImmersion {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    IsOpenImmersion (basicOpenSubschemeInclusion h) := by
  dsimp [basicOpenSubschemeInclusion]
  infer_instance

instance basicOpenLocalizationSpecMap_isOpenImmersion {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    IsOpenImmersion (basicOpenLocalizationSpecMap h) := by
  dsimp [basicOpenLocalizationSpecMap]
  infer_instance

noncomputable def basicOpenRestrictFunctorIso {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    Scheme.Modules.restrictFunctor (basicOpenMap g) ≅
      Scheme.Modules.restrictFunctor (basicOpenMap f) ⋙
        Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h) :=
  (Scheme.Modules.restrictFunctorCongr (basicOpenLocalizationSpecMap_comp h)).symm ≪≫
    Scheme.Modules.restrictFunctorComp (basicOpenLocalizationSpecMap h) (basicOpenMap f)

noncomputable def basicOpenHomRestrictionMap {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    (((Scheme.Modules.restrictFunctor (basicOpenMap f)).obj (tilde M)) ⟶
      ((Scheme.Modules.restrictFunctor (basicOpenMap f)).obj (tilde N))) →
    (((Scheme.Modules.restrictFunctor (basicOpenMap g)).obj (tilde M)) ⟶
      ((Scheme.Modules.restrictFunctor (basicOpenMap g)).obj (tilde N))) := fun ψ =>
  (basicOpenRestrictFunctorIso h).hom.app (tilde M) ≫
    (Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)).map ψ ≫
      (basicOpenRestrictFunctorIso h).inv.app (tilde N)

private theorem equivTensorProduct_symm_natural {R : Type u} [CommRing R]
    {P Q : Type u} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (S : Submonoid R) (φ : P →ₗ[R] Q) :
    (LocalizedModule.equivTensorProduct S Q).symm.toLinearMap.comp
      (LinearMap.baseChange (Localization S) φ) =
    (LocalizedModule.map S φ).comp
      (LocalizedModule.equivTensorProduct S P).symm.toLinearMap := by
  ext r
  simp [TensorProduct.AlgebraTensorModule.curry_apply, LinearMap.baseChange_tmul,
    LocalizedModule.equivTensorProduct_symm_apply_tmul_one]

private theorem basicOpenTildeHomSectionsEquiv_global {f : R}
    [Module.FinitePresentation (R : Type u) M] (φ : M ⟶ N) :
    basicOpenTildeHomSectionsEquiv M N f
      ((basicOpenSectionsIso
        (ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) f)
        (LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R)))) =
    (Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ) := by
  apply (restrictTildeHomToLocalizedLinearMap M N f).injective
  have hcomp :
      localizedHomComparison (R := (R : Type u)) (M := (M : Type u))
        (N := (N : Type u)) (Submonoid.powers (f : R))
        (LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R))) =
        LocalizedModule.map (Submonoid.powers (f : R)) φ.hom := by
    ext x
    simp [localizedHomComparison, LinearMap.baseChangeHom_apply, Localization.mk_one]
    simpa [LinearMap.comp_apply] using DFunLike.congr_fun (equivTensorProduct_symm_natural
      (Submonoid.powers (f : R)) φ.hom)
      ((LocalizedModule.equivTensorProduct (Submonoid.powers (f : R)) M) x)
  let H : ModuleCat R := ModuleCat.of R
    ((M : Type u) →ₗ[(R : Type u)] (N : Type u))
  let s := basicOpenSectionsIso H f
    (LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R)))
  have hs : (basicOpenSectionsIso H f).symm s =
      LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R)) := by simp [s]
  unfold basicOpenTildeHomSectionsEquiv
  simp only [Equiv.trans_apply]
  change (restrictTildeHomToLocalizedLinearMap M N f)
      ((restrictTildeHomToLocalizedLinearMap M N f).symm
        ((localizedHomComparison (R := (R : Type u)) (M := (M : Type u))
          (N := (N : Type u)) (Submonoid.powers (f : R))).toEquiv
          ((basicOpenSectionsIso H f).symm.toEquiv s))) = _
  simp only [Equiv.apply_symm_apply]
  change (localizedHomComparison (R := (R : Type u)) (M := (M : Type u))
      (N := (N : Type u)) (Submonoid.powers (f : R))).toEquiv
      ((basicOpenSectionsIso H f).symm s) = _
  rw [hs]
  change localizedHomComparison (R := (R : Type u)) (M := (M : Type u))
      (N := (N : Type u)) (Submonoid.powers (f : R))
      (LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R))) = _
  rw [hcomp]
  let ℓ : LocalizedModule.Away (f : R) M →ₗ[Localization.Away (f : R)]
      LocalizedModule.Away (f : R) N :=
    LocalizedModule.map (Submonoid.powers (f : R)) φ.hom
  change ℓ = (restrictTildeHomToLocalizedLinearMap M N f)
    ((Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ))
  have hnat := restrictTildeAwayIso_naturality f φ
  have hnatBasic :
      (Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ) ≫
          (restrictTildeAwayIso f N).hom =
        (restrictTildeAwayIso f M).hom ≫
          (tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
            (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
    simpa [basicOpenMap] using hnat
  have hnat' : (restrictTildeAwayIso f M).inv ≫
      (Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ) ≫
      (restrictTildeAwayIso f N).hom =
        (tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
          (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom)) := by
    calc
      _ = (restrictTildeAwayIso f M).inv ≫
          ((Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ) ≫
            (restrictTildeAwayIso f N).hom) := by rfl
      _ = (restrictTildeAwayIso f M).inv ≫
          ((restrictTildeAwayIso f M).hom ≫
            (tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
              (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom))) := by
        rw [hnatBasic]
      _ = _ := by simp
  have hpre : (tilde.fullyFaithfulFunctor.homEquiv).symm
      ((tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
        (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom))) =
      ModuleCat.ofHom ℓ := by
    change tilde.fullyFaithfulFunctor.preimage
      ((tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
        (ModuleCat.ofHom ℓ)) = _
    exact tilde.fullyFaithfulFunctor.preimage_map _
  unfold restrictTildeHomToLocalizedLinearMap
  simp only [Equiv.trans_apply, Iso.homCongr_apply]
  rw [hnat']
  change ℓ = ModuleCat.homEquiv
    ((tilde.fullyFaithfulFunctor.homEquiv).symm
      ((tilde.functor (CommRingCat.of (Localization.Away (f : R)))).map
        (ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) φ.hom))))
  exact (congrArg ModuleCat.homEquiv hpre).symm

theorem basicOpenHomRestrictionMap_global {f g : R}
    [Module.FinitePresentation (R : Type u) M]
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (φ : M ⟶ N) :
    basicOpenHomRestrictionMap M N h
      (basicOpenTildeHomSectionsEquiv M N f
        ((basicOpenSectionsIso
          (ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) f)
          (LocalizedModule.mk φ.hom (1 : Submonoid.powers (f : R))))) =
    basicOpenTildeHomSectionsEquiv M N g
      ((basicOpenSectionsIso
        (ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) g)
        (LocalizedModule.mk φ.hom (1 : Submonoid.powers (g : R)))) := by
  rw [basicOpenTildeHomSectionsEquiv_global (M := M) (N := N) (f := f) φ,
    basicOpenTildeHomSectionsEquiv_global (M := M) (N := N) (f := g) φ]
  let I := basicOpenRestrictFunctorIso h
  have hn := I.hom.naturality (tilde.map φ)
  change I.hom.app (tilde M) ≫
      (Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)).map
        ((Scheme.Modules.restrictFunctor (basicOpenMap f)).map (tilde.map φ)) ≫
      I.inv.app (tilde N) =
    (Scheme.Modules.restrictFunctor (basicOpenMap g)).map (tilde.map φ)
  change I.hom.app (tilde M) ≫
      (Scheme.Modules.restrictFunctor (basicOpenMap f) ⋙
        Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)).map
        (tilde.map φ) ≫ I.inv.app (tilde N) = _
  rw [← Category.assoc, ← hn]
  rw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]

noncomputable def basicOpenNestedObjectIso {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (M : ModuleCat R) :
    (Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)).obj
        (tilde (ModuleCat.of (CommRingCat.of (Localization.Away (f : R)))
          (LocalizedModule.Away (f : R) M))) ≅
      tilde (ModuleCat.of (CommRingCat.of (Localization.Away (g : R)))
        (LocalizedModule.Away (g : R) M)) := by
  let I := basicOpenRestrictFunctorIso h
  let F := Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)
  exact (F.mapIso (restrictTildeAwayIso f M)).symm ≪≫
    (asIso (I.inv.app (tilde M))) ≪≫ restrictTildeAwayIso g M


open scoped ModuleCat.Algebra

private abbrev locCat (f : R) := CommRingCat.of (Localization.Away (f : R))

private abbrev locMod (f : R) (M : ModuleCat.{u} R) : ModuleCat.{u} (locCat f) :=
  ModuleCat.of (locCat f) (LocalizedModule.Away (f : R) M)

variable {M N}

private noncomputable def localHomRes {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (p : locMod f M ⟶ locMod f N) : locMod g M ⟶ locMod g N :=
  tilde.fullyFaithfulFunctor.preimage
    ((basicOpenNestedObjectIso h M).inv ≫
      (Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)).map ((tilde.functor (locCat f)).map p) ≫
      (basicOpenNestedObjectIso h N).hom)

private theorem localHomRes_comp {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    {P : ModuleCat.{u} R} (p : locMod f M ⟶ locMod f N) (q : locMod f N ⟶ locMod f P) :
    localHomRes h (p ≫ q) = localHomRes h p ≫ localHomRes h q := by
  let T := tilde.functor (locCat f) ⋙ Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)
  let K (M : ModuleCat R) : T.obj (locMod f M) ≅ (tilde.functor (locCat g)).obj (locMod g M) :=
    basicOpenNestedObjectIso h M
  let U := tilde.fullyFaithfulFunctor (R := locCat g)
  apply U.map_injective
  change (tilde.functor (locCat g)).map (U.preimage
    ((K M).inv ≫ T.map (p ≫ q) ≫ (K P).hom)) =
      (tilde.functor (locCat g)).map (U.preimage ((K M).inv ≫ T.map p ≫ (K N).hom) ≫
        U.preimage ((K N).inv ≫ T.map q ≫ (K P).hom))
  rw [U.map_preimage, (tilde.functor (locCat g)).map_comp, U.map_preimage, U.map_preimage,
    T.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

private theorem localHomRes_add {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (p q : locMod f M ⟶ locMod f N) :
    localHomRes h (p + q) = localHomRes h p + localHomRes h q := by
  let U := tilde.fullyFaithfulFunctor (R := locCat g)
  let F := Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)
  have hFf : (tilde.functor (locCat f)).IsLeftAdjoint := tilde.adjunction.isLeftAdjoint
  have hFg : (tilde.functor (locCat g)).IsLeftAdjoint := tilde.adjunction.isLeftAdjoint
  have := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (tilde.functor (locCat f))
  have := CategoryTheory.Limits.preservesBinaryBiproducts_of_preservesBinaryCoproducts
    (tilde.functor (locCat g))
  have : (tilde.functor (locCat f)).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have : (tilde.functor (locCat g)).Additive := Functor.additive_of_preservesBinaryBiproducts _
  let e := Scheme.Modules.restrictFunctorIsoPullback (basicOpenLocalizationSpecMap h)
  have : F.Additive := Functor.additive_of_iso e.symm
  let T := tilde.functor (locCat f) ⋙ F
  have hTa : T.map (p + q) = T.map p + T.map q := by
    change F.map ((tilde.functor (locCat f)).map (p + q)) =
      F.map ((tilde.functor (locCat f)).map p) + F.map ((tilde.functor (locCat f)).map q)
    rw [(tilde.functor (locCat f)).map_add, F.map_add]
  let K (M : ModuleCat R) : T.obj (locMod f M) ≅ (tilde.functor (locCat g)).obj (locMod g M) :=
    basicOpenNestedObjectIso h M
  apply U.map_injective
  change (tilde.functor (locCat g)).map (U.preimage
    ((K M).inv ≫ T.map (p + q) ≫ (K N).hom)) =
      (tilde.functor (locCat g)).map (U.preimage ((K M).inv ≫ T.map p ≫ (K N).hom) +
        U.preimage ((K M).inv ≫ T.map q ≫ (K N).hom))
  rw [U.map_preimage, (tilde.functor (locCat g)).map_add, U.map_preimage, U.map_preimage,
    hTa, Preadditive.add_comp, Preadditive.comp_add]

private noncomputable def localizeMap (f : R) (p : M ⟶ N) :
    locMod f M ⟶ locMod f N :=
  ModuleCat.ofHom (LocalizedModule.map (Submonoid.powers (f : R)) p.hom)

private theorem localHomRes_localizeMap {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) (p : M ⟶ N) :
    localHomRes h (localizeMap f p) = localizeMap g p := by
  let U := tilde.fullyFaithfulFunctor (R := locCat g)
  let F := Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)
  let J := basicOpenRestrictFunctorIso h
  let s := tilde.map p
  let e (f : R) (M : ModuleCat R) := restrictTildeAwayIso f M
  have he (f : R) : tilde.map (localizeMap f p) =
      (e f M).inv ≫ (Scheme.Modules.restrictFunctor (basicOpenMap f)).map s ≫ (e f N).hom := by
    have hn : (Scheme.Modules.restrictFunctor (basicOpenMap f)).map s ≫ (e f N).hom =
        (e f M).hom ≫ tilde.map (localizeMap f p) :=
      restrictTildeAwayIso_naturality f p
    rw [hn, Iso.inv_hom_id_assoc]
  apply U.map_injective
  change (tilde.functor (locCat g)).map (U.preimage
    ((basicOpenNestedObjectIso h M).inv ≫ F.map (tilde.map (localizeMap f p)) ≫
      (basicOpenNestedObjectIso h N).hom)) = tilde.map (localizeMap g p)
  rw [U.map_preimage, he, he]
  change ((F.mapIso (e f M)).symm ≪≫ asIso (J.inv.app (tilde M)) ≪≫ e g M).inv ≫ _ ≫
    ((F.mapIso (e f N)).symm ≪≫ asIso (J.inv.app (tilde N)) ≪≫ e g N).hom = _
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    asIso_hom, asIso_inv]
  rw [← Category.assoc (F.map (e f N).hom), ← F.map_comp, Iso.hom_inv_id, F.map_id, Category.id_comp]
  rw [← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
    show inv (J.inv.app (tilde M)) = J.hom.app (tilde M) from
      (IsIso.inv_eq_of_hom_inv_id (Iso.inv_hom_id_app J (tilde M)))]
  congr 1

private theorem localizeMap_smul_id (f : R) (M : ModuleCat.{u} R) (r : R) :
    localizeMap f ((r : R) • (𝟙 M)) = (r : R) • (𝟙 (locMod f M)) := by
  apply ModuleCat.hom_ext
  change LocalizedModule.map (Submonoid.powers (f : R)) ((r : R) • (LinearMap.id : M →ₗ[R] M)) =
    (r : R) • (LinearMap.id : locMod f M →ₗ[locCat f] locMod f M)
  rw [map_smul, LocalizedModule.map_id]

private theorem localHomRes_smul {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (r : R) (p : locMod f M ⟶ locMod f N) :
    localHomRes h ((r : R) • p) = (r : R) • localHomRes h p := by
  have hf : p ≫ ((r : R) • (𝟙 (locMod f N))) = (r : R) • p := by
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)
  rw [← hf, localHomRes_comp,
    ← localizeMap_smul_id f N r, localHomRes_localizeMap, localizeMap_smul_id g N r]
  apply ModuleCat.hom_ext
  exact LinearMap.ext (fun _ => rfl)

private noncomputable def localHomResLinear {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    (locMod f M ⟶ locMod f N) →ₗ[(R : Type u)] (locMod g M ⟶ locMod g N) where
  toFun := localHomRes h
  map_add' := localHomRes_add h
  map_smul' := localHomRes_smul h


variable (M N) [Module.FinitePresentation (R : Type u) M]

private noncomputable def localHomEquiv (f : R) :
    LocalizedModule.Away (f : R) ((M : Type u) →ₗ[(R : Type u)] (N : Type u)) ≃ₗ[(R : Type u)]
      (locMod f M ⟶ locMod f N) :=
  ((localizedHomComparison (M := (M : Type u)) (N := (N : Type u))
      (Submonoid.powers (f : R))).restrictScalars (R : Type u)) ≪≫ₗ
    (ModuleCat.homLinearEquiv (M := locMod f M) (N := locMod f N) (S := (R : Type u))).symm

private theorem localHomEquiv_unit (f : R) (p : M ⟶ N) :
    localHomEquiv M N f (LocalizedModule.mk p.hom (1 : Submonoid.powers (f : R))) =
      localizeMap f p := by
  apply ModuleCat.hom_ext
  change localizedHomComparison (M := (M : Type u)) (N := (N : Type u))
    (Submonoid.powers (f : R)) (LocalizedModule.mk p.hom (1 : Submonoid.powers (f : R))) =
      LocalizedModule.map (Submonoid.powers (f : R)) p.hom
  ext x
  simp [localizedHomComparison, LinearMap.baseChangeHom_apply, Localization.mk_one]
  simpa [LinearMap.comp_apply] using DFunLike.congr_fun (equivTensorProduct_symm_natural
    (Submonoid.powers (f : R)) p.hom)
    ((LocalizedModule.equivTensorProduct (Submonoid.powers (f : R)) M) x)

private theorem localHomRestriction_compatibility {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (x : LocalizedModule.Away (f : R) ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) :
    localHomRes h (localHomEquiv M N f x) =
      localHomEquiv M N g (basicOpenLocalizationMap h x) := by
  let H := (M : Type u) →ₗ[(R : Type u)] (N : Type u)
  let j := basicOpenLocalizationMap (M := H) h
  let E := localHomEquiv M N
  let L := (E g).symm.toLinearMap.comp ((localHomResLinear (M := M) (N := N) h).comp (E f).toLinearMap)
  have hs : Submonoid.powers (f : R) ≤ (Submonoid.powers (g : R)).saturation.toSubmonoid :=
    Submonoid.powers_le.mpr (((basicOpen_le_tfae (g : R) (f : R)).out 6 1).mp h)
  have hloc := isLocalizedModule_saturation (M := H) (Submonoid.powers (g : R))
  have he : L = j := by
    apply IsLocalizedModule.ext (Submonoid.powers (f : R)) (LocalizedModule.mkLinearMap _ H)
    · intro s
      exact hloc.map_units ⟨s, hs s.property⟩
    · rw [basicOpenLocalizationMap_comp_mkLinearMap]
      ext p
      change (E g).symm (localHomRes h (E f (LocalizedModule.mk p (1 : Submonoid.powers (f : R))))) =
        LocalizedModule.mk p (1 : Submonoid.powers (g : R))
      let q : M ⟶ N := ModuleCat.ofHom p
      change (E g).symm (localHomRes h (E f
        (LocalizedModule.mk q.hom (1 : Submonoid.powers (f : R))))) =
          LocalizedModule.mk q.hom (1 : Submonoid.powers (g : R))
      rw [localHomEquiv_unit, localHomRes_localizeMap, ← localHomEquiv_unit,
        LinearEquiv.symm_apply_apply]
  apply (E g).symm.injective
  change L x = (E g).symm (E g (j x))
  rw [LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun he x


private noncomputable def localHomSheafEquiv (f : R) :
    (locMod f M ⟶ locMod f N) ≃
      ((Scheme.Modules.restrictFunctor (basicOpenMap f)).obj (tilde M) ⟶
        (Scheme.Modules.restrictFunctor (basicOpenMap f)).obj (tilde N)) :=
  (tilde.fullyFaithfulFunctor (R := locCat f)).homEquiv.trans
    (Iso.homCongr (restrictTildeAwayIso f M) (restrictTildeAwayIso f N)).symm

omit [Module.FinitePresentation (R : Type u) M] in
private theorem localHomSheafEquiv_restrict {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (u : locMod f M ⟶ locMod f N) :
    basicOpenHomRestrictionMap M N h (localHomSheafEquiv M N f u) =
      localHomSheafEquiv M N g (localHomRes h u) := by
  let F := Scheme.Modules.restrictFunctor (basicOpenLocalizationSpecMap h)
  let J := basicOpenRestrictFunctorIso h
  let e (f : R) (M : ModuleCat R) := restrictTildeAwayIso f M
  let T := tilde.functor (locCat f) ⋙ F
  let K (M : ModuleCat R) : T.obj (locMod f M) ≅ (tilde.functor (locCat g)).obj (locMod g M) :=
    basicOpenNestedObjectIso h M
  let U := tilde.fullyFaithfulFunctor (R := locCat g)
  change J.hom.app (tilde M) ≫ F.map ((e f M).hom ≫
      (tilde.functor (locCat f)).map u ≫ (e f N).inv) ≫ J.inv.app (tilde N) =
    (e g M).hom ≫ (tilde.functor (locCat g)).map
      (U.preimage ((K M).inv ≫ T.map u ≫ (K N).hom)) ≫ (e g N).inv
  rw [U.map_preimage]
  change _ = (e g M).hom ≫
    ((F.mapIso (e f M)).symm ≪≫ asIso (J.inv.app (tilde M)) ≪≫ e g M).inv ≫
      T.map u ≫ ((F.mapIso (e f N)).symm ≪≫ asIso (J.inv.app (tilde N)) ≪≫ e g N).hom ≫
        (e g N).inv
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc,
    asIso_hom, asIso_inv, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  rw [show inv (J.inv.app (tilde M)) = J.hom.app (tilde M) from
    IsIso.inv_eq_of_hom_inv_id (Iso.inv_hom_id_app J (tilde M))]
  rfl

theorem basicOpenTildeHomSectionsEquiv_restrict {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (x : LocalizedModule.Away (f : R) ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) :
    let H := ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))
    basicOpenHomRestrictionMap M N h
        (basicOpenTildeHomSectionsEquiv M N f (basicOpenSectionsIso H f x)) =
      basicOpenTildeHomSectionsEquiv M N g
        (basicOpenSectionsIso H g (basicOpenLocalizationMap h x)) := by
  let H := ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))
  have eq (f : R) (x : LocalizedModule.Away (f : R) H) :
      basicOpenTildeHomSectionsEquiv M N f (basicOpenSectionsIso H f x) =
        localHomSheafEquiv M N f (localHomEquiv M N f x) := by
    change (restrictTildeHomToLocalizedLinearMap M N f).symm
      (localizedHomComparison (M := (M : Type u)) (N := (N : Type u)) (Submonoid.powers (f : R))
        ((basicOpenSectionsIso H f).symm (basicOpenSectionsIso H f x))) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  dsimp only
  rw [eq, eq, localHomSheafEquiv_restrict, localHomRestriction_compatibility]


/-- The canonical basic-open comparisons of EGA I.1.3.12(ii) are natural for
the actual restrictions of maps between associated module sheaves. -/
theorem basicOpenTildeHomSectionsEquiv_naturality {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R))
    (s : (modulesSpecToSheaf.obj (tilde (ModuleCat.of R
      ((M : Type u) →ₗ[(R : Type u)] (N : Type u))))).presheaf.obj
        (Opposite.op (PrimeSpectrum.basicOpen (f : R)))) :
    let H := ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))
    basicOpenHomRestrictionMap M N h (basicOpenTildeHomSectionsEquiv M N f s) =
      basicOpenTildeHomSectionsEquiv M N g
        ((modulesSpecToSheaf.obj (tilde H)).presheaf.map (homOfLE h).op s) := by
  let H := ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))
  obtain ⟨x, rfl⟩ := (basicOpenSectionsIso H f).surjective s
  have hsec : (modulesSpecToSheaf.obj (tilde H)).presheaf.map (homOfLE h).op
      (basicOpenSectionsIso H f x) = basicOpenSectionsIso H g (basicOpenLocalizationMap h x) :=
    DFunLike.congr_fun (basicOpenSectionsIso_restrict H h) x
  dsimp only
  rw [hsec]
  exact basicOpenTildeHomSectionsEquiv_restrict M N h x

end ProjectSinthome.EGAI.AssociatedSheaf
