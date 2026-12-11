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

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
