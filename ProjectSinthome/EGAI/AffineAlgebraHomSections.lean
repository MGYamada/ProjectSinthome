module

public import ProjectSinthome.EGAI.AffineAlgebraModules
public import ProjectSinthome.EGAI.AssociatedSheaf.InternalHom

/-! Internal Hom for modules over associated affine algebras in EGA I.1.3.13. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

open AssociatedSheaf

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) (M N : ModuleCat.{u} S)

set_option backward.isDefEq.respectTransparency false in
/-- The map on affine algebras obtained by localizing at a function on the base. -/
noncomputable def affineAlgebraAwayMap (f : R) :
    CommRingCat.of (Localization.Away (f : R)) ⟶
      CommRingCat.of (Localization.Away (φ f : S)) :=
  CommRingCat.ofHom (IsLocalization.Away.map (Localization.Away (f : R))
    (Localization.Away (φ f : S)) φ.hom f)

set_option backward.isDefEq.respectTransparency false in
/-- The affine localization square commutes as a square of ring maps. -/
theorem affineAlgebraAwayMap_comm (f : R) :
    CommRingCat.ofHom (algebraMap R (Localization.Away (f : R))) ≫
        affineAlgebraAwayMap φ f =
      φ ≫ CommRingCat.ofHom (algebraMap S (Localization.Away (φ f : S))) := by
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change (IsLocalization.Away.map (Localization.Away (f : R))
    (Localization.Away (φ f : S)) φ.hom f) (algebraMap R (Localization.Away (f : R)) r) =
      algebraMap S (Localization.Away (φ f : S)) (φ r)
  unfold IsLocalization.Away.map
  exact IsLocalization.map_eq _ r

set_option backward.isDefEq.respectTransparency false in
/-- Sections on each principal open of the associated algebra module are sections on the
corresponding principal open of the algebra spectrum. -/
noncomputable def affineAlgebraModuleBasicSectionsEquiv (f : R) (P : ModuleCat.{u} S) :
    (((affineAlgebraModuleFunctor φ).obj P).val.obj (op (PrimeSpectrum.basicOpen f)) : Type u) ≃
      (((modulesSpecToSheaf.obj (tilde P)).presheaf.obj
        (op (PrimeSpectrum.basicOpen (φ f : S)))) : Type u) := by
  change (((modulesSpecToSheaf.obj (tilde P)).presheaf.obj
    (op ((Opens.map (Spec.map φ).base).obj (PrimeSpectrum.basicOpen f)))) : Type u) ≃ _
  rw [SpecMap_preimage_basicOpen]

set_option backward.isDefEq.respectTransparency false in
/-- The chartwise Hom comparison for modules over an associated commutative algebra,
with the module structures over the localized algebra retained. -/
noncomputable def affineAlgebraBasicHomSectionsEquiv [Module.FinitePresentation (S : Type u) M]
    (f : R) :
    (((affineAlgebraModuleFunctor φ).obj
      (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u)))).val.obj
        (op (PrimeSpectrum.basicOpen f)) : Type u) ≃
    (((affineAlgebraModuleFunctor (affineAlgebraAwayMap φ f)).obj
      (ModuleCat.of (Localization.Away (φ f : S)) (LocalizedModule.Away (φ f : S) M))) ⟶
     ((affineAlgebraModuleFunctor (affineAlgebraAwayMap φ f)).obj
      (ModuleCat.of (Localization.Away (φ f : S)) (LocalizedModule.Away (φ f : S) N)))) := by
  let e := affineAlgebraModuleBasicSectionsEquiv φ f
    (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u)))
  let l := (basicOpenSectionsIso
    (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u))) (φ f)).symm.toEquiv
  let h := (localizedHomComparison (M := (M : Type u)) (N := (N : Type u))
    (Submonoid.powers (φ f : S))).toEquiv
  let A := CommRingCat.of (Localization.Away (φ f : S))
  let X : ModuleCat A := ModuleCat.of A (LocalizedModule.Away (φ f : S) M)
  let Y : ModuleCat A := ModuleCat.of A (LocalizedModule.Away (φ f : S) N)
  let c := (ModuleCat.homEquiv (M := X) (N := Y)).symm
  exact e.trans (l.trans (h.trans (c.trans
    (affineAlgebraModuleFunctorFullyFaithful (affineAlgebraAwayMap φ f)).homEquiv)))


set_option backward.isDefEq.respectTransparency false in
/-- The affine algebra chart comparison is the comparison for the actual
restriction on the preimage principal open, followed by full faithfulness of
the associated algebra's module functor. -/
theorem affineAlgebraBasicHomSectionsEquiv_apply
    [Module.FinitePresentation (S : Type u) M] (f : R)
    (s : (((affineAlgebraModuleFunctor φ).obj
      (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u)))).val.obj
        (op (PrimeSpectrum.basicOpen f)) : Type u)) :
    affineAlgebraBasicHomSectionsEquiv φ M N f s =
      (affineAlgebraModuleFunctorFullyFaithful (affineAlgebraAwayMap φ f)).homEquiv
        (ModuleCat.ofHom (restrictTildeHomToLocalizedLinearMap M N (φ f)
          (basicOpenTildeHomSectionsEquiv M N (φ f)
            (affineAlgebraModuleBasicSectionsEquiv φ f
              (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u))) s)))) := by
  rw [show ∀ t, restrictTildeHomToLocalizedLinearMap M N (φ f)
        (basicOpenTildeHomSectionsEquiv M N (φ f) t) =
      localizedHomComparison (M := (M : Type u)) (N := (N : Type u))
        (Submonoid.powers (φ f : S))
        ((basicOpenSectionsIso
          (ModuleCat.of S ((M : Type u) →ₗ[(S : Type u)] (N : Type u))) (φ f)).symm t) from
    fun t => (restrictTildeHomToLocalizedLinearMap M N (φ f)).apply_symm_apply _]
  rfl

/-- The transition between the affine charts of two nested principal opens. -/
noncomputable def principalOpenAwayTransition {A : CommRingCat} {f g : A}
    (h : PrimeSpectrum.basicOpen (g : A) ≤ PrimeSpectrum.basicOpen (f : A)) :
    CommRingCat.of (Localization.Away (f : A)) ⟶
      CommRingCat.of (Localization.Away (g : A)) :=
  Spec.preimage (basicOpenLocalizationSpecMap h)

private theorem principalOpenAwayTransition_base {A : CommRingCat} {f g : A}
    (h : PrimeSpectrum.basicOpen (g : A) ≤ PrimeSpectrum.basicOpen (f : A)) :
    CommRingCat.ofHom (algebraMap A (Localization.Away (f : A))) ≫ principalOpenAwayTransition h =
      CommRingCat.ofHom (algebraMap A (Localization.Away (g : A))) := by
  apply Spec.map_injective
  change Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (f : A))) ≫
      Spec.preimage (basicOpenLocalizationSpecMap h)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away (g : A))))
  rw [AlgebraicGeometry.Spec.map_comp, Spec.map_preimage]
  exact basicOpenLocalizationSpecMap_comp h

set_option backward.isDefEq.respectTransparency false in
/-- Inverse image preserves inclusions of principal opens. -/
theorem affinePrincipalOpenPreimage_le {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    PrimeSpectrum.basicOpen (φ g : S) ≤ PrimeSpectrum.basicOpen (φ f : S) := by
  let i : principalOpenFamily R g ⟶ principalOpenFamily R f := homOfLE h
  have h' := ((Opens.map (Spec.map φ).base).map i).le
  change (Opens.map (Spec.map φ).base).obj (PrimeSpectrum.basicOpen (g : R)) ≤
      (Opens.map (Spec.map φ).base).obj (PrimeSpectrum.basicOpen (f : R)) at h'
  rw [SpecMap_preimage_basicOpen, SpecMap_preimage_basicOpen] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
/-- The basic-open localization square for an affine algebra map commutes. -/
theorem affineAlgebraAwayTransition_square {f g : R}
    (h : PrimeSpectrum.basicOpen (g : R) ≤ PrimeSpectrum.basicOpen (f : R)) :
    affineAlgebraAwayMap φ f ≫ principalOpenAwayTransition (affinePrincipalOpenPreimage_le φ h) =
      principalOpenAwayTransition h ≫ affineAlgebraAwayMap φ g := by
  let hS := affinePrincipalOpenPreimage_le φ h
  let aS := principalOpenAwayTransition hS
  have hSbase : CommRingCat.ofHom (algebraMap S (Localization.Away (φ f : S))) ≫ aS =
      CommRingCat.ofHom (algebraMap S (Localization.Away (φ g : S))) :=
    principalOpenAwayTransition_base hS
  have hRbase := principalOpenAwayTransition_base h
  have hl :
      CommRingCat.ofHom (algebraMap R (Localization.Away (f : R))) ≫
          (affineAlgebraAwayMap φ f ≫ aS) =
        φ ≫
          CommRingCat.ofHom (algebraMap S (Localization.Away (φ g : S))) := by
    calc
      _ = (CommRingCat.ofHom (algebraMap R (Localization.Away (f : R))) ≫
          affineAlgebraAwayMap φ f) ≫ aS := by simp [Category.assoc]
      _ = (φ ≫
          CommRingCat.ofHom (algebraMap S (Localization.Away (φ f : S)))) ≫ aS := by
        rw [affineAlgebraAwayMap_comm φ f]
      _ = φ ≫
          (CommRingCat.ofHom (algebraMap S (Localization.Away (φ f : S))) ≫ aS) := by
        simp [Category.assoc]
      _ = _ := by rw [hSbase]
  have hr :
      CommRingCat.ofHom (algebraMap R (Localization.Away (f : R))) ≫
          (principalOpenAwayTransition h ≫ affineAlgebraAwayMap φ g) =
        φ ≫
          CommRingCat.ofHom (algebraMap S (Localization.Away (φ g : S))) := by
    calc
      _ = (CommRingCat.ofHom (algebraMap R (Localization.Away (f : R))) ≫
          principalOpenAwayTransition h) ≫ affineAlgebraAwayMap φ g := by simp [Category.assoc]
      _ = CommRingCat.ofHom (algebraMap R (Localization.Away (g : R))) ≫
          affineAlgebraAwayMap φ g := by rw [hRbase]
      _ = _ := affineAlgebraAwayMap_comm φ g
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (Submonoid.powers (f : R))
  have heq := congrArg CommRingCat.Hom.hom (hl.trans hr.symm)
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_assoc] using heq

section InternalHom

variable [Module.FinitePresentation (S : Type u) M]

/-- For associated modules over an affine algebra, take the sheaf of linear
maps on the preimages of opens of the base spectrum. -/
noncomputable def affineAlgebraInternalHomSheaf : TopCat.Sheaf (Type u) (Spec R) :=
  (TopCat.Sheaf.pushforward (Type u) (Spec.map φ).base).obj (internalHomSheaf M N)

/-- The underlying sheaf of the module associated to the algebra-linear Hom. -/
noncomputable abbrev affineAlgebraAssociatedHomTypeSheaf : TopCat.Sheaf (Type u) (Spec R) :=
  (sheafCompose (Opens.grothendieckTopology (Spec R)) (CategoryTheory.forget AddCommGrpCat.{u})).obj
    ((SheafOfModules.toSheaf (affineAlgebraSheaf φ)).obj
      ((affineAlgebraModuleFunctor φ).obj (ModuleCat.of S (M →ₗ[S] N))))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineAlgebraAssociatedHomDirectImageIso :
    (TopCat.Sheaf.pushforward (Type u) (Spec.map φ).base).obj (associatedHomTypeSheaf M N) ≅
      affineAlgebraAssociatedHomTypeSheaf φ M N :=
  Iso.refl _

/-- EGA I.1.3.13. The affine algebra internal Hom comparison, including its
restriction maps, is the direct image of the comparison on the algebra spectrum. -/
noncomputable def affineAlgebraInternalHomIso :
    affineAlgebraInternalHomSheaf φ M N ≅ affineAlgebraAssociatedHomTypeSheaf φ M N :=
  (TopCat.Sheaf.pushforward (Type u) (Spec.map φ).base).mapIso (internalHomSheafIso M N) ≪≫
    affineAlgebraAssociatedHomDirectImageIso φ M N

section BasisRestriction

local notation "DR" => principalOpenFamily R
local notation "DS" => principalOpenFamily S

/-- Inverse image on the indexing categories of the principal-open bases. -/
noncomputable def affinePrincipalOpenPreimage :
    InducedCategory (Spec R).Opens DR ⥤ InducedCategory (Spec S).Opens DS where
  obj f := φ f
  map k := ⟨homOfLE (affinePrincipalOpenPreimage_le φ (leOfHom k.hom))⟩
  map_id _ := InducedCategory.hom_ext (Subsingleton.elim _ _)
  map_comp _ _ := InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- Taking the preimage of a basic open agrees with the basic open of the
image element, with the same maps on the indexing categories. -/
noncomputable def affinePrincipalOpenPreimageIso :
    inducedFunctor DR ⋙ Opens.map (Spec.map φ).base ≅
      affinePrincipalOpenPreimage φ ⋙ inducedFunctor DS :=
  NatIso.ofComponents (fun f => eqToIso (SpecMap_preimage_basicOpen φ (f : R)))
    (fun _ => Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The affine algebra Hom comparison on the principal-open basis, with its
transition maps induced by restriction on the preimage principal opens. -/
noncomputable def affineAlgebraInternalHomBasisIso :
    (inducedFunctor DR).op ⋙ (affineAlgebraAssociatedHomTypeSheaf φ M N).obj ≅
      (affinePrincipalOpenPreimage φ).op ⋙ internalHomOnBasicOpens M N := by
  let P := (associatedHomTypeSheaf M N).obj
  let e := (Functor.opComp (inducedFunctor DR) (Opens.map (Spec.map φ).base)).symm ≪≫
    NatIso.op (affinePrincipalOpenPreimageIso φ).symm ≪≫
    Functor.opComp (affinePrincipalOpenPreimage φ) (inducedFunctor DS)
  let E : (inducedFunctor DR).op ⋙ (Opens.map (Spec.map φ).base).op ⋙ P ≅
      (affinePrincipalOpenPreimage φ).op ⋙ (inducedFunctor DS).op ⋙ P :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e P ≪≫
      Functor.associator _ _ _
  exact (Functor.isoWhiskerLeft (inducedFunctor DR).op
    ((sheafToPresheaf _ _).mapIso (affineAlgebraAssociatedHomDirectImageIso φ M N).symm)) ≪≫
    E ≪≫ Functor.isoWhiskerLeft (affinePrincipalOpenPreimage φ).op (associatedHomBasisIso M N)

end BasisRestriction

end InternalHom

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
