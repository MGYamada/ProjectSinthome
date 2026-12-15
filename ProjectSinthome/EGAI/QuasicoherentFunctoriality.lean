module

public import ProjectSinthome.EGAI.AssociatedSheaf.Exact
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Sheafify

/-! Affine image and inverse image comparisons in EGA I (1960), §1.6. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped ChangeOfRings TensorProduct

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

open AssociatedSheaf

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Global sections of a direct image are global sections with restricted scalars. -/
noncomputable def globalSectionsPushforwardIso (F : (Spec S).Modules) :
    moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward (Spec.map φ)).obj F) ≅
      (ModuleCat.restrictScalars φ.hom).obj (moduleSpecΓFunctor.obj F) := by
  let H := TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙
    (evaluation _ _).obj (op ⊤)
  exact H.mapIso ((pushforwardCompModulesSpecToSheafIso φ).app F)

/-- The global-section comparison is natural in the sheaf. -/
noncomputable def globalSectionsPushforwardNatIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (globalSectionsPushforwardIso φ) fun {F G} f => by
    let H := TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙ (evaluation _ _).obj (op ⊤)
    exact (Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ) H).hom.naturality f

/-- EGA I.1.6.5, the inverse image of an associated sheaf is associated to the
extension of scalars. The natural comparison identifies the two left adjoints. -/
noncomputable def tildePullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  Adjunction.leftAdjointUniq
    (Adjunction.ofNatIsoRight
      ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
      (globalSectionsPushforwardNatIso φ))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))

/-- EGA I.1.6.3, the natural comparison of direct image with the associated sheaf
of the restricted module. It is induced by the comparison on global sections. -/
noncomputable def tildeRestrictScalarsIso :
    ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) := by
  let restrictScalars := ModuleCat.restrictScalars φ.hom
  let pushforward := Scheme.Modules.pushforward (Spec.map φ)
  let tildePushforward := tilde.functor S ⋙ pushforward
  let sectionsIso : restrictScalars ≅ tildePushforward ⋙ moduleSpecΓFunctor :=
    (Functor.leftUnitor restrictScalars).symm ≪≫
      Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S)) restrictScalars ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (tilde.functor S) (globalSectionsPushforwardNatIso φ).symm ≪≫
      (Functor.associator _ _ _).symm
  let counit := Functor.whiskerLeft tildePushforward (tilde.adjunction (R := R)).counit
  let counitIso : tildePushforward ⋙ (moduleSpecΓFunctor ⋙ tilde.functor R) ≅ tildePushforward :=
    NatIso.ofComponents (fun M => by
      letI : IsIso (tilde M).fromTildeΓ := isIso_fromTildeΓ_iff.mpr ⟨M, ⟨Iso.refl _⟩⟩
      exact @asIso _ _ _ _ (counit.app M) (isIso_fromTildeΓ_pushforward φ (tilde M)))
      (fun f => counit.naturality f)
  exact Functor.isoWhiskerRight sectionsIso (tilde.functor R) ≪≫
    Functor.associator _ _ _ ≪≫ counitIso

private theorem pushforward_essImage {F : (Spec S).Modules}
    (hF : (tilde.functor S).essImage F) :
    (tilde.functor R).essImage ((Scheme.Modules.pushforward (Spec.map φ)).obj F) := by
  have : IsIso F.fromTildeΓ := isIso_fromTildeΓ_iff.mpr hF
  exact isIso_fromTildeΓ_iff.mp (isIso_fromTildeΓ_pushforward φ F)

/-- EGA I.1.6.4, direct image of affine quasi-coherent modules preserves exactness. -/
theorem pushforward_exact_of_isQuasicoherent (C : ShortComplex (Spec S).Modules)
    (h₁ : C.X₁.IsQuasicoherent) (h₂ : C.X₂.IsQuasicoherent) (h₃ : C.X₃.IsQuasicoherent)
    (hC : C.Exact) : (C.map (Scheme.Modules.pushforward (Spec.map φ))).Exact := by
  have qc (F : (Spec S).Modules) (h : F.IsQuasicoherent) : (tilde.functor S).essImage F :=
    isIso_fromTildeΓ_iff.mp ((isQuasicoherent_iff_isIso_fromTildeΓ F).mp h)
  have hΓ := (globalSections_exact_iff_of_essImage C (qc _ h₁) (qc _ h₂) (qc _ h₃)).mp hC
  have hrestrict := ModuleCat.restrictScalars_map_exact φ.hom _ hΓ
  have hp := (ShortComplex.exact_iff_of_iso (C.mapNatIso (globalSectionsPushforwardNatIso φ))).mpr
    hrestrict
  exact (globalSections_exact_iff_of_essImage _ (pushforward_essImage φ (qc _ h₁))
    (pushforward_essImage φ (qc _ h₂)) (pushforward_essImage φ (qc _ h₃))).mpr hp

/-- EGA I.1.6.6, the images of the sections `m` generate the extended module. -/
theorem span_extension_unit (M : ModuleCat R) :
    Submodule.span S
      (Set.range (α := ((ModuleCat.extendScalars φ.hom).obj M : Type u))
        (fun m : M => (1 : S) ⊗ₜ[R, φ.hom] m)) = ⊤ := by
  let η : M → (ModuleCat.extendScalars φ.hom).obj M :=
    fun m => (1 : S) ⊗ₜ[R, φ.hom] m
  change Submodule.span S (Set.range η) = ⊤
  apply top_unique
  intro z _
  refine TensorProduct.inductionOn z (fun s m => ?_)
    (fun _ _ ha hb => Submodule.add_mem _ ha hb)
  have hm := Submodule.subset_span (R := S) (Set.mem_range_self (f := η) m)
  let a : S := s
  have hs := Submodule.smul_mem _ a hm
  have he : a • η m = (s ⊗ₜ[R, φ.hom] m : (ModuleCat.extendScalars φ.hom).obj M) := by
    have h := ModuleCat.ExtendScalars.smul_tmul φ.hom a (1 : S) m
    rw [mul_one] at h
    exact h
  exact he ▸ hs

/-- EGA I.1.6.7, the scalar-extension and restriction counit on a pure tensor. -/
theorem extension_counit_tmul (M : ModuleCat S) (s : S) (m : M) :
    (ModuleCat.extendRestrictScalarsAdj φ.hom).counit.app M (s ⊗ₜ[R, φ.hom] m) = s • m := by
  rfl

section HomBaseChange

variable (R A M N : Type*) [CommRing R] [CommRing A] [Algebra R A]
variable [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- The canonical change-of-rings map on Hom modules, evaluated on pure tensors.
The finite-presentation hypothesis from EGA I.1.6.8 is retained; it is not
needed to define the map, only for the surrounding sheaf-Hom comparison. -/
theorem homBaseChange_tmul
    [Module.FinitePresentation R M] (a b : A) (f : M →ₗ[R] N) (m : M) :
    LinearMap.tensorProduct R A M N (a ⊗ₜ[R] f) (b ⊗ₜ[R] m) =
      (a * b) ⊗ₜ[R] f m := by
  simp only [LinearMap.tensorProduct, TensorProduct.AlgebraTensorModule.lift_tmul]
  rfl

end HomBaseChange

section SheafHomBaseChange

variable (M N : ModuleCat R)

local notation "L" => Scheme.Modules.pullback (Spec.map φ)
local notation "E" => ModuleCat.extendScalars φ.hom

/-- The affine Hom base-change map, using the scalar-extension functor's
module structures. -/
noncomputable def affineHomBaseChange :
    (E).obj (ModuleCat.of R (M →ₗ[R] N)) ⟶ ModuleCat.of S ((E).obj M →ₗ[S] (E).obj N) := by
  letI : Algebra R S := φ.hom.toAlgebra
  change ModuleCat.of S (S ⊗[R] (M →ₗ[R] N)) ⟶
    ModuleCat.of S ((S ⊗[R] M) →ₗ[S] (S ⊗[R] N))
  exact ModuleCat.ofHom (LinearMap.tensorProduct R S M N)

set_option backward.isDefEq.respectTransparency false in
/-- The Hom base-change map sends each original map to its scalar extension. -/
theorem affineHomBaseChange_unit (f : M →ₗ[R] N) :
    affineHomBaseChange φ M N ((1 : S) ⊗ₜ[R, φ.hom] f) = ((E).map (ModuleCat.ofHom f)).hom := by
  let : Algebra R S := φ.hom.toAlgebra
  change LinearMap.tensorProduct R S M N ((1 : S) ⊗ₜ[R] f) = LinearMap.baseChange S f
  simp only [LinearMap.tensorProduct, TensorProduct.AlgebraTensorModule.lift_tmul]
  exact one_smul S _

/-- The inverse-image comparison on associated Hom modules. -/
@[expose]
noncomputable def affineSheafHomBaseChange :
    (L).obj ((tilde.functor R).obj (ModuleCat.of (R : Type u)
      ((M : Type u) →ₗ[(R : Type u)] (N : Type u)))) ⟶
      (tilde.functor S).obj (ModuleCat.of (S : Type u)
        (((E).obj M : Type u) →ₗ[(S : Type u)] ((E).obj N : Type u))) :=
  (tildePullbackIso φ).hom.app _ ≫ (tilde.functor S).map (affineHomBaseChange φ M N)

set_option backward.isDefEq.respectTransparency false in
/-- After the canonical affine identifications, the image of an original global
module map induces the inverse image of its associated sheaf map. -/
theorem affineSheafHomBaseChange_global (f : M →ₗ[R] N) :
    ((L).map ((tilde.functor R).map (ModuleCat.ofHom f))) ≫ (tildePullbackIso φ).hom.app N =
      (tildePullbackIso φ).hom.app M ≫ (tilde.functor S).map
        (ModuleCat.ofHom (affineHomBaseChange φ M N ((1 : S) ⊗ₜ[R, φ.hom] f))) := by
  rw [affineHomBaseChange_unit]
  exact (tildePullbackIso φ).hom.naturality (ModuleCat.ofHom f)

end SheafHomBaseChange

section ExtensionQuotient

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]

/-- EGA I.1.6.9: the affine quotient algebra after extension of scalars is the
quotient by the extended ideal. -/
noncomputable def affineQuotientBaseChange (I : Ideal R) :
    (S ⧸ (I.map (algebraMap R S))) ≃ₐ[S] S ⊗[R] (R ⧸ I) :=
  Algebra.TensorProduct.quotIdealMapEquivTensorQuot S I

/-- The comparison sends the class of `s` to `s ⊗ 1`, hence its inverse sends
`s ⊗ 1` to the class of `s`. -/
theorem affineQuotientBaseChange_symm_tmul_one (I : Ideal R) (s : S) :
    (affineQuotientBaseChange I).symm (s ⊗ₜ[R] (1 : R ⧸ I)) =
      Ideal.Quotient.mk (I.map (algebraMap R S)) s := by
  simpa [affineQuotientBaseChange] using
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul (B := S) I s
      (1 : R))

end ExtensionQuotient

section ExtendedIdealAction

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M]

/-- The action of an ideal after extension of scalars agrees with the original
ideal action after restricting scalars. This is the module-level equality used
in EGA I.1.6.9. -/
theorem extendedIdeal_smul_eq_restrict (I : Ideal R) :
    ((I.map (algebraMap R S)) • (⊤ : Submodule S M)).restrictScalars R =
      I • ((⊤ : Submodule S M).restrictScalars R) :=
  Submodule.restrictScalars_map_smul_eq I ⊤

/-- The quotient form of the preceding equality: tensoring by `R/I` kills
exactly the submodule generated by the extended ideal action. -/
noncomputable def moduleQuotientBaseChange (I : Ideal R) :
    (R ⧸ I) ⊗[R] M ≃ₗ[R]
      M ⧸ ((I.map (algebraMap R S)) • (⊤ : Submodule S M)).restrictScalars R := by
  exact (TensorProduct.quotTensorEquivQuotSMul M I).trans <|
    Submodule.Quotient.equiv _ _ (LinearEquiv.refl R M) (by
      simpa using (extendedIdeal_smul_eq_restrict (R := R) (S := S) (M := M) I).symm)

end ExtendedIdealAction

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extendedSelfIso :
    (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R R) ≅ ModuleCat.of S S := by
  let _ := φ.hom.toAlgebra
  exact (TensorProduct.AlgebraTensorModule.rid R S S).toModuleIso

set_option backward.isDefEq.respectTransparency false in
private noncomputable def extendedQuotientIso (I : Ideal R) :
    (ModuleCat.extendScalars φ.hom).obj (ModuleCat.of R (R ⧸ I)) ≅
      ModuleCat.of S (S ⧸ I.map φ.hom) := by
  let _ := φ.hom.toAlgebra
  exact (affineQuotientBaseChange (S := S) I).symm.toLinearEquiv.toModuleIso

set_option backward.isDefEq.respectTransparency false in
private theorem extendedQuotientIso_comm (I : Ideal R) :
    (ModuleCat.extendScalars φ.hom).map (ModuleCat.ofHom (Ideal.Quotient.mkₐ R I).toLinearMap) ≫
        (extendedQuotientIso φ I).hom =
      (extendedSelfIso φ).hom ≫
        ModuleCat.ofHom (Ideal.Quotient.mkₐ S (I.map φ.hom)).toLinearMap := by
  let _ := φ.hom.toAlgebra
  apply ModuleCat.ExtendScalars.hom_ext
  intro r
  change (affineQuotientBaseChange (S := S) I).symm
      ((1 : S) ⊗ₜ[R] Ideal.Quotient.mk I r) = Ideal.Quotient.mk (I.map φ.hom) (φ r * 1)
  exact Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul (B := S) I (1 : S) r

/-- The inverse image of the structure module, in the associated-module presentation. -/
noncomputable def pullbackTildeSelfIso :
    (Scheme.Modules.pullback (Spec.map φ)).obj (tilde (ModuleCat.of R R)) ≅
      tilde (ModuleCat.of S S) :=
  (tildePullbackIso φ).app (ModuleCat.of R R) ≪≫
    (tilde.functor S).mapIso (extendedSelfIso φ)

/-- The inverse image of the module associated to an affine quotient is canonically
the module associated to the quotient by the extended ideal. -/
noncomputable def pullbackTildeQuotientIso (I : Ideal R) :
    (Scheme.Modules.pullback (Spec.map φ)).obj (tilde (ModuleCat.of R (R ⧸ I))) ≅
      tilde (ModuleCat.of S (S ⧸ I.map φ.hom)) :=
  (tildePullbackIso φ).app (ModuleCat.of R (R ⧸ I)) ≪≫
    (tilde.functor S).mapIso (extendedQuotientIso φ I)

set_option backward.isDefEq.respectTransparency false in
/-- The quotient comparison commutes with the quotient map from the structure module. -/
theorem pullbackTildeQuotientIso_comm (I : Ideal R) :
    (Scheme.Modules.pullback (Spec.map φ)).map
      (tilde.map (ModuleCat.ofHom (Ideal.Quotient.mkₐ R I).toLinearMap)) ≫
        (pullbackTildeQuotientIso φ I).hom =
      (pullbackTildeSelfIso φ).hom ≫
        tilde.map (ModuleCat.ofHom (Ideal.Quotient.mkₐ S (I.map φ.hom)).toLinearMap) := by
  let q := ModuleCat.ofHom (Ideal.Quotient.mkₐ R I).toLinearMap
  let p := ModuleCat.ofHom (Ideal.Quotient.mkₐ S (I.map φ.hom)).toLinearMap
  let F := tilde.functor S
  let G := tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ)
  let H := ModuleCat.extendScalars φ.hom
  let α := (tildePullbackIso φ).hom
  change G.map q ≫ α.app _ ≫ F.map (extendedQuotientIso φ I).hom =
    (α.app _ ≫ F.map (extendedSelfIso φ).hom) ≫ F.map p
  calc
    _ = (G.map q ≫ α.app _) ≫ F.map (extendedQuotientIso φ I).hom :=
      (Category.assoc _ _ _).symm
    _ = (α.app _ ≫ (H ⋙ F).map q) ≫ F.map (extendedQuotientIso φ I).hom :=
      congrArg (fun k => k ≫ F.map (extendedQuotientIso φ I).hom) (α.naturality q)
    _ = α.app _ ≫ F.map (H.map q ≫ (extendedQuotientIso φ I).hom) := by
      rw [Category.assoc, Functor.comp_map, F.map_comp]
    _ = α.app _ ≫ F.map ((extendedSelfIso φ).hom ≫ p) :=
      congrArg (fun k => α.app _ ≫ F.map k) (extendedQuotientIso_comm φ I)
    _ = _ := by rw [F.map_comp, Category.assoc]

section LocalizationStructureSheaf

open TopCat.Presheaf

variable (R : CommRingCat.{u}) (W : Submonoid R)

local notation "φ" => CommRingCat.ofHom (algebraMap R (Localization W))
set_option quotPrecheck false in
local notation "j" => (Spec.sheafedSpaceMap φ).hom
set_option quotPrecheck false in
local notation "A" => (Spec.sheafedSpaceObj R).sheaf
set_option quotPrecheck false in
local notation "B" => (Spec.sheafedSpaceObj (CommRingCat.of (Localization W))).sheaf

/-- EGA I.1.6.2: the inverse image of the structure sheaf along the localization
map, in the category of sheaves of rings, is canonically the structure sheaf
on the spectrum of the localized ring. -/
noncomputable def localizationStructureSheafIso :
    (TopCat.Sheaf.pullback CommRingCat (j).base).obj A ≅ B := by
  let P := ((TopCat.Presheaf.pullback CommRingCat (j).base).obj (A).1)
  let T := Opens.grothendieckTopology (Spec.sheafedSpaceObj (CommRingCat.of (Localization W))).carrier
  let k₀ : P ⟶ (B).1 :=
    ((TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat (j).base).homEquiv _ _).symm
      (j).c
  let k := ((sheafificationAdjunction T CommRingCat).homEquiv P B).symm k₀
  have hk : k₀ = toSheafify T P ≫ k.1 := by
    let a := sheafificationAdjunction T CommRingCat
    exact ((a.homEquiv P B).apply_symm_apply k₀).symm.trans (a.homEquiv_apply _ _ k)
  have hk₀ :
      (TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat (j).base).unit.app (A).1 ≫
        (TopCat.Presheaf.pushforward CommRingCat (j).base).map k₀ = (j).c := by
    let a := TopCat.Presheaf.pullbackPushforwardAdjunction CommRingCat (j).base
    exact (a.homEquiv_apply _ _ k₀).symm.trans
      ((a.homEquiv _ _).apply_symm_apply (j).c)
  have hIso : IsIso k := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso k).2
    intro x
    let st := stalkFunctor CommRingCat x
    have hcomp : stalkPullbackHom CommRingCat (j).base (A).1 x ≫ st.map k₀ = (j).stalkMap x := by
      apply stalk_hom_ext
      intro U hU
      erw [germ_stalkPullbackHom_assoc]
      erw [stalkFunctor_map_germ]
      erw [PresheafedSpace.stalkMap_germ]
      erw [← Category.assoc]
      congr 1
      exact congrArg (fun f => f.app (op U)) hk₀
    have hlocal := isIso_specMap_stalkMap_localization R W x
    have : IsIso (stalkPullbackHom CommRingCat (j).base (A).1 x) :=
      (stalkPullbackIso CommRingCat (j).base (A).1 x).isIso_hom
    have : IsIso (stalkPullbackHom CommRingCat (j).base (A).1 x ≫ st.map k₀) := hcomp ▸ hlocal
    have : IsIso (st.map k₀) :=
      IsIso.of_isIso_comp_left (stalkPullbackHom CommRingCat (j).base (A).1 x) (st.map k₀)
    have : IsIso (st.map (toSheafify T P)) := stalkFunctor_map_unit_toSheafify_isIso x _ P
    have : IsIso (st.map (toSheafify T P) ≫ st.map k.1) := by rw [← st.map_comp, ← hk]; infer_instance
    exact IsIso.of_isIso_comp_left (st.map (toSheafify T P)) (st.map k.1)
  exact (TopCat.Sheaf.pullbackIso CommRingCat (j).base).app A ≪≫ @asIso _ _ _ _ k hIso

end LocalizationStructureSheaf

section AdjunctionComparison

local notation "ΓR" => (moduleSpecΓFunctor (R := R))
local notation "ΓS" => (moduleSpecΓFunctor (R := S))
local notation "L" => Scheme.Modules.pullback (Spec.map φ)
local notation "P" => Scheme.Modules.pushforward (Spec.map φ)
local notation "adj" => Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)
local notation "ex" => ModuleCat.extendRestrictScalarsAdj φ.hom
local notation "res" => ModuleCat.restrictScalars φ.hom
local notation "ν" => globalSectionsPushforwardNatIso φ
local notation "α" => tildePullbackIso φ

set_option backward.isDefEq.respectTransparency false in
/-- The affine pullback comparison intertwines the two units on global sections. -/
theorem tildePullbackIso_unit (M : ModuleCat R) :
    (tilde.adjunction (R := R)).unit.app M ≫
      (ΓR).map ((adj).unit.app (tilde M)) ≫ (ν).hom.app ((L).obj (tilde M)) ≫
      (ΓS ⋙ res).map ((α).hom.app M) =
    (ex).unit.app M ≫ (res).map ((tilde.adjunction (R := S)).unit.app
      ((ModuleCat.extendScalars φ.hom).obj M)) := by
  let a := (tilde.adjunction (R := R)).comp adj
  let b := (ex).comp (tilde.adjunction (R := S))
  have h := Adjunction.unit_leftAdjointUniq_hom_app (a.ofNatIsoRight ν) b M
  simpa only [a, b, Adjunction.ofNatIsoRight_unit, Adjunction.comp_unit_app, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.comp_obj, Category.assoc, tildePullbackIso] using! h

set_option backward.isDefEq.respectTransparency false in
/-- The affine pullback comparison intertwines the counits after the comparison
between global sections of a direct image and restriction of scalars. -/
theorem tildePullbackIso_counit (F : (Spec S).Modules) :
    (α).hom.app ((ΓS ⋙ res).obj F) ≫
      (tilde.functor S).map ((ex).counit.app ((ΓS).obj F)) ≫
      (tilde.adjunction (R := S)).counit.app F =
    (tilde.functor R ⋙ L).map ((ν).inv.app F) ≫
      (L).map ((tilde.adjunction (R := R)).counit.app ((P).obj F)) ≫ (adj).counit.app F := by
  let a := (tilde.adjunction (R := R)).comp adj
  let b := (ex).comp (tilde.adjunction (R := S))
  have h := Adjunction.leftAdjointUniq_hom_app_counit (a.ofNatIsoRight ν) b F
  simpa only [a, b, Adjunction.ofNatIsoRight_counit, Adjunction.comp_counit_app, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.comp_obj, Category.assoc, tildePullbackIso] using! h


/-- Global sections on the inverse image of an associated sheaf are the
extension of scalars of the original module. -/
noncomputable def globalSectionsTildePullbackIso (M : ModuleCat R) :
    (ΓS).obj ((L).obj (tilde M)) ≅ (ModuleCat.extendScalars φ.hom).obj M :=
  (ΓS).mapIso ((α).app M) ≪≫
    (tilde.toTildeΓNatIso.app ((ModuleCat.extendScalars φ.hom).obj M)).symm

/-- The section map of the pullback, starting with sections induced by elements
of the original module and keeping the target's restricted scalar action. -/
noncomputable def pullbackSectionMap (M : ModuleCat R) :
    M ⟶ (res).obj ((ΓS).obj ((L).obj (tilde M))) :=
  (tilde.adjunction (R := R)).unit.app M ≫
    (ΓR).map ((adj).unit.app (tilde M)) ≫ (ν).hom.app ((L).obj (tilde M))

set_option backward.isDefEq.respectTransparency false in
/-- Under the affine section identifications, the original section m maps to 1 ⊗ m. -/
theorem globalSectionsTildePullbackIso_map (M : ModuleCat R) :
    pullbackSectionMap φ M ≫
      (res).map (globalSectionsTildePullbackIso φ M).hom =
        (ex).unit.app M := by
  have H := tildePullbackIso_unit φ M
  let d := ((tilde.toTildeΓNatIso (R := S)).app
    ((ModuleCat.extendScalars φ.hom).obj M))
  have hd : (tilde.adjunction (R := S)).unit.app
      ((ModuleCat.extendScalars φ.hom).obj M) = d.hom := rfl
  have hc : pullbackSectionMap φ M ≫
      (ΓS ⋙ res).map ((α).hom.app M) = (ex).unit.app M ≫ (res).map d.hom := by
    simpa only [pullbackSectionMap, Category.assoc, hd] using! H
  change pullbackSectionMap φ M ≫
    (res).map ((ΓS).map ((α).hom.app M) ≫ d.inv) = _
  rw [Functor.map_comp, ← Category.assoc, ← Functor.comp_map, hc, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, (res).map_id]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.6. The images of the original sections generate the module of
global sections on the pullback over the target ring. -/
theorem span_pullbackSectionMap (M : ModuleCat R) :
    let Q := (ΓS).obj ((L).obj (tilde M))
    Submodule.span S (Set.range (fun m : M => (pullbackSectionMap φ M m : Q))) = ⊤ := by
  dsimp only
  let Q := (ΓS).obj ((L).obj (tilde M))
  let a : M → Q := fun m => pullbackSectionMap φ M m
  let e := (globalSectionsTildePullbackIso φ M).toLinearEquiv
  have h : e ∘ a = fun m : M => (1 : S) ⊗ₜ[R,φ.hom] m := by
    funext m
    exact congrArg (fun k => k.hom m) (globalSectionsTildePullbackIso_map φ M)
  change Submodule.span S (Set.range a) = ⊤
  apply (Submodule.map_eq_top_iff (e := e)).mp
  rw [Submodule.map_span]
  change Submodule.span S (e '' Set.range a) = ⊤
  rw [← Set.range_comp, h]
  exact span_extension_unit φ M

end AdjunctionComparison

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
