module

public import ProjectSinthome.EGAI.AssociatedSheaf.Tensor
public import ProjectSinthome.EGAI.AssociatedSheaf
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Localization

/-! The tensor product comparison for associated sheaves in EGA I.1.3.12(i). -/

public section

namespace ProjectSinthome.EGAI.AssociatedSheaf

open Algebra TensorProduct AlgebraicGeometry AlgebraicGeometry.StructureSheaf CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry

universe u

section PointwiseTensor

variable {R : Type u} [CommRing R]
variable {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

set_option quotPrecheck false in
local notation "Γ(" M ", " U ")" =>
  (structureSheafInType R M).obj.obj (Opposite.op U)

noncomputable def fiberRingEquiv (x : PrimeSpectrum.Top R) :
    Localization x.asIdeal.primeCompl ≃ₐ[R]
      StructureSheaf.Localizations R x :=
  IsLocalization.algEquiv x.asIdeal.primeCompl _ _

theorem fiberRingEquiv_smul (x : PrimeSpectrum.Top R)
    (a : Localization x.asIdeal.primeCompl)
    (m : StructureSheaf.Localizations M x) :
    fiberRingEquiv x a • m = a • m := by
  obtain ⟨⟨r, q⟩, rfl⟩ := IsLocalization.mk'_surjective
    (R := R) x.asIdeal.primeCompl a
  induction m using LocalizedModule.induction_on with
  | _ m s => simp [fiberRingEquiv]

/-- The pointwise tensor of two locally fractional sections, sent to the localization
of `M ⊗ N` by the canonical localized tensor equivalence. -/
noncomputable def rawOpenTensorValue (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) (x : U) :
    StructureSheaf.Localizations (M ⊗[R] N) x.1 :=
  (localizedTensorComparisonOverLocalization x.1.asIdeal.primeCompl M N)
    (s.1 x ⊗ₜ[Localization x.1.asIdeal.primeCompl] t.1 x)

/-- A pure tensor of locally fractional sections is locally fractional in the localized
fiber of `M ⊗ N`. -/
theorem rawOpenTensorValue_isLocallyFraction (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (StructureSheaf.isLocallyFraction R (M ⊗[R] N)).pred
      (rawOpenTensorValue U s t) := by
  intro x
  obtain ⟨V, hxV, iVU, m, sm, hm⟩ := s.2 x
  obtain ⟨W, hxW, iWU, n, sn, hn⟩ := t.2 x
  refine ⟨V ⊓ W, ⟨hxV, hxW⟩, homOfLE (inf_le_left.trans iVU.le),
    m ⊗ₜ[R] n, sm * sn, fun y ↦ ?_⟩
  obtain ⟨hsm, hsy⟩ := hm ⟨y.1, y.2.1⟩
  obtain ⟨hsn, hty⟩ := hn ⟨y.1, y.2.2⟩
  refine ⟨y.1.asIdeal.primeCompl.mul_mem hsm hsn, ?_⟩
  have hpointV : (homOfLE (inf_le_left.trans iVU.le)) y = iVU ⟨y.1, y.2.1⟩ :=
    Subtype.ext rfl
  have hpointW : (homOfLE (inf_le_left.trans iVU.le)) y = iWU ⟨y.1, y.2.2⟩ :=
    Subtype.ext rfl
  have hsy' : s.1 ((homOfLE (inf_le_left.trans iVU.le)) y) =
      LocalizedModule.mk m ⟨sm, hsm⟩ := by
    convert hsy using 1
  have hty' : t.1 ((homOfLE (inf_le_left.trans iVU.le)) y) =
      LocalizedModule.mk n ⟨sn, hsn⟩ := by
    convert hty using 1
  dsimp [rawOpenTensorValue]
  rw [hsy', hty']
  rw [localizedTensorComparisonOverLocalization_mk_tmul]
  congr 1


/-- The pointwise fraction values assemble to a section on any open. -/
@[expose]
noncomputable def rawOpenTensorSection (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) : Γ(M ⊗[R] N, U) :=
  ⟨rawOpenTensorValue U s t, rawOpenTensorValue_isLocallyFraction U s t⟩

@[simp]
theorem rawOpenTensorSection_apply (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) (x : U) :
    (rawOpenTensorSection U s t).1 x = rawOpenTensorValue U s t x := rfl

theorem rawOpenTensorSection_add_left (U : Opens (PrimeSpectrum.Top R))
    (s s' : Γ(M, U)) (t : Γ(N, U)) :
    rawOpenTensorSection U (s + s') t = rawOpenTensorSection U s t +
      rawOpenTensorSection U s' t := by
  apply Subtype.ext
  funext x
  dsimp [rawOpenTensorSection, rawOpenTensorValue]
  rw [TensorProduct.add_tmul, map_add]
  rfl

theorem rawOpenTensorSection_add_right (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t t' : Γ(N, U)) :
    rawOpenTensorSection U s (t + t') = rawOpenTensorSection U s t +
      rawOpenTensorSection U s t' := by
  apply Subtype.ext
  funext x
  dsimp [rawOpenTensorSection, rawOpenTensorValue]
  rw [TensorProduct.tmul_add, map_add]
  rfl

theorem rawOpenTensorValue_smul_left (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) (x : U) :
    rawOpenTensorValue U (a • s) t x = rawOpenTensorValue U s (a • t) x := by
  let b := (fiberRingEquiv x.1).symm (a.1 x)
  have hs : (a • s).1 x = b • s.1 x := by
    change (a.1 x) • s.1 x = b • s.1 x
    rw [← fiberRingEquiv_smul x.1 b (s.1 x)]
    congr 1
    exact ((fiberRingEquiv x.1).apply_symm_apply (a.1 x)).symm
  have ht : (a • t).1 x = b • t.1 x := by
    change (a.1 x) • t.1 x = b • t.1 x
    rw [← fiberRingEquiv_smul x.1 b (t.1 x)]
    congr 1
    exact ((fiberRingEquiv x.1).apply_symm_apply (a.1 x)).symm
  dsimp [rawOpenTensorValue]
  rw [hs, ht]
  rw [← TensorProduct.smul_tmul b (s.1 x) (t.1 x)]

theorem rawOpenTensorValue_smul_section_left (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) (x : U) :
    rawOpenTensorValue U (a • s) t x =
      a.1 x • rawOpenTensorValue U s t x := by
  let b := (fiberRingEquiv x.1).symm (a.1 x)
  have hs : (a • s).1 x = b • s.1 x := by
    change (a.1 x) • s.1 x = b • s.1 x
    rw [← fiberRingEquiv_smul x.1 b (s.1 x)]
    congr 1
    exact ((fiberRingEquiv x.1).apply_symm_apply (a.1 x)).symm
  dsimp [rawOpenTensorValue]
  rw [hs, ← TensorProduct.smul_tmul' b (s.1 x) (t.1 x), LinearEquiv.map_smul]
  calc
    _ = fiberRingEquiv x.1 b •
        (localizedTensorComparisonOverLocalization x.1.asIdeal.primeCompl M N
          (s.1 x ⊗ₜ[Localization x.1.asIdeal.primeCompl] t.1 x)) :=
      (fiberRingEquiv_smul x.1 b
        (localizedTensorComparisonOverLocalization x.1.asIdeal.primeCompl M N
          (s.1 x ⊗ₜ[Localization x.1.asIdeal.primeCompl] t.1 x))).symm
    _ = a.1 x • _ := by simp [b]

theorem rawOpenTensorValue_smul_section_right (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) (x : U) :
    rawOpenTensorValue U s (a • t) x =
      a.1 x • rawOpenTensorValue U s t x := by
  calc
    rawOpenTensorValue U s (a • t) x = rawOpenTensorValue U (a • s) t x :=
      (rawOpenTensorValue_smul_left U a s t x).symm
    _ = a.1 x • rawOpenTensorValue U s t x := rawOpenTensorValue_smul_section_left U a s t x

theorem rawOpenTensorSection_smul_left (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) :
    rawOpenTensorSection U (a • s) t = a • rawOpenTensorSection U s t := by
  apply Subtype.ext
  funext x
  exact rawOpenTensorValue_smul_section_left U a s t x

theorem rawOpenTensorSection_smul_right (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) :
    rawOpenTensorSection U s (a • t) = a • rawOpenTensorSection U s t := by
  apply Subtype.ext
  funext x
  exact rawOpenTensorValue_smul_section_right U a s t x

theorem rawOpenTensorSection_smul_balanced (U : Opens (PrimeSpectrum.Top R))
    (a : Γ(R, U)) (s : Γ(M, U)) (t : Γ(N, U)) :
    rawOpenTensorSection U (a • s) t = rawOpenTensorSection U s (a • t) := by
  apply Subtype.ext
  funext x
  exact rawOpenTensorValue_smul_left U a s t x

theorem rawOpenTensorSection_res (U V : Opens (PrimeSpectrum.Top R)) (i : V ⟶ U)
    (s : Γ(M, U)) (t : Γ(N, U)) :
    (structureSheafInType R (M ⊗[R] N)).obj.map i.op (rawOpenTensorSection U s t) =
      rawOpenTensorSection V
        ((structureSheafInType R M).obj.map i.op s)
        ((structureSheafInType R N).obj.map i.op t) := by
  apply Subtype.ext
  funext x
  rfl

noncomputable def rawOpenTensorRightLinearMap (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) : Γ(N, U) →ₗ[Γ(R, U)] Γ(M ⊗[R] N, U) where
  toFun t := rawOpenTensorSection U s t
  map_add' t t' := rawOpenTensorSection_add_right U s t t'
  map_smul' a t := rawOpenTensorSection_smul_right U a s t

noncomputable def rawOpenTensorLeftLinearMap (U : Opens (PrimeSpectrum.Top R)) :
    Γ(M, U) →ₗ[Γ(R, U)]
      (Γ(N, U) →ₗ[Γ(R, U)] Γ(M ⊗[R] N, U)) where
  toFun s := rawOpenTensorRightLinearMap U s
  map_add' s s' := by
    ext t
    exact rawOpenTensorSection_add_left U s s' t
  map_smul' a s := by
    ext t
    exact rawOpenTensorSection_smul_left U a s t

/-- The EGA pure-tensor map on sections over an arbitrary open, before
sheafification. -/
noncomputable def rawOpenTensorSectionMap (U : Opens (PrimeSpectrum.Top R)) :
    Γ(M, U) ⊗[Γ(R, U)] Γ(N, U) →ₗ[Γ(R, U)] Γ(M ⊗[R] N, U) :=
  TensorProduct.lift (rawOpenTensorLeftLinearMap U)

@[simp]
theorem rawOpenTensorSectionMap_tmul (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) :
    rawOpenTensorSectionMap U (s ⊗ₜ[Γ(R, U)] t) = rawOpenTensorSection U s t := by
  simp [rawOpenTensorSectionMap, rawOpenTensorLeftLinearMap, rawOpenTensorRightLinearMap]

noncomputable abbrev associatedModulePresheaf (M : Type u)
    [AddCommGroup M] [Module R M] :
    PresheafOfModulesOfCommRing (structurePresheafInCommRingCat R) :=
  moduleStructurePresheaf R M

set_option backward.isDefEq.respectTransparency false in
@[expose]
noncomputable def rawOpenTensorModuleCatApp
    (U : Opens (PrimeSpectrum.Top R)) :
    (PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (associatedModulePresheaf (R := R) M)
      (associatedModulePresheaf (R := R) N)).obj (Opposite.op U) ⟶
      (associatedModulePresheaf (R := R) (M ⊗[R] N)).obj (Opposite.op U) := by
  let F := PresheafOfModulesOfCommRing.Monoidal.tensorObj
    (associatedModulePresheaf (R := R) M)
    (associatedModulePresheaf (R := R) N)
  let G := associatedModulePresheaf (R := R) (M ⊗[R] N)
  let φ : (forget₂ (ModuleCat ((structurePresheafInCommRingCat R).obj (Opposite.op U)))
      AddCommGrpCat).obj (F.obj (Opposite.op U)) ⟶
      (forget₂ (ModuleCat ((structurePresheafInCommRingCat R).obj (Opposite.op U)))
      AddCommGrpCat).obj (G.obj (Opposite.op U)) :=
    AddCommGrpCat.ofHom (rawOpenTensorSectionMap U).toAddMonoidHom
  exact ModuleCat.homMk φ (by
    intro r
    ext z
    simp [ModuleCat.smul, φ]
    exact ((rawOpenTensorSectionMap U).map_smul r z).symm)


@[simp]
theorem rawOpenTensorModuleCatApp_tmul (U : Opens (PrimeSpectrum.Top R))
    (s : Γ(M, U)) (t : Γ(N, U)) :
    ModuleCat.Hom.hom (rawOpenTensorModuleCatApp (R := R) U)
      (s ⊗ₜ[↑((structurePresheafInCommRingCat R).obj (Opposite.op U))] t) =
      rawOpenTensorSection U s t := by
  change rawOpenTensorSectionMap U (s ⊗ₜ[Γ(R, U)] t) = rawOpenTensorSection U s t
  rw [rawOpenTensorSectionMap_tmul]

@[simp]
theorem associatedModulePresheaf_map_op_apply {X Y : (Opens (PrimeSpectrum.Top R))ᵒᵖ}
    (f : X ⟶ Y) (s : Γ(M, X.unop)) :
    ModuleCat.Hom.hom ((associatedModulePresheaf (R := R) M).map f) s =
      (structureSheafInType R M).obj.map f s := by
  rfl

@[expose]
noncomputable def moduleToRawOpenSection (U : Opens (PrimeSpectrum.Top R)) :
    M →ₗ[R] Γ(M, U) := StructureSheaf.toOpenₗ R M U

theorem moduleToRawOpenSection_apply (U : Opens (PrimeSpectrum.Top R)) (m : M) (x : U) :
    (moduleToRawOpenSection (R := R) (M := M) U m).1 x =
      LocalizedModule.mk m (1 : x.1.asIdeal.primeCompl) := by
  rfl

theorem rawOpenTensorSection_moduleToRawOpenSection (U : Opens (PrimeSpectrum.Top R))
    (m : M) (n : N) :
    rawOpenTensorSection U (moduleToRawOpenSection (R := R) (M := M) U m)
        (moduleToRawOpenSection (R := R) (M := N) U n) =
      moduleToRawOpenSection (R := R) (M := M ⊗[R] N) U (m ⊗ₜ[R] n) := by
  apply Subtype.ext
  funext x
  dsimp [rawOpenTensorSection, rawOpenTensorValue]
  rw [moduleToRawOpenSection_apply, moduleToRawOpenSection_apply,
    moduleToRawOpenSection_apply]
  simp [localizedTensorComparisonOverLocalization_mk_tmul]

set_option linter.style.haveILetI false in
noncomputable def basicOpenTensorSectionsLinearIso (f : R) :
    let U := PrimeSpectrum.basicOpen f
    Γ(M, U) ⊗[Γ(R, U)] Γ(N, U) ≃ₗ[Γ(R, U)] Γ(M ⊗[R] N, U) := by
  dsimp only
  let U := PrimeSpectrum.basicOpen f
  let T : Type u := Γ(R, U)
  let S := Submonoid.powers (f : R)
  letI : IsLocalization.Away f T := inferInstanceAs (IsLocalization.Away f Γ(R, U))
  let fM := moduleToRawOpenSection (R := R) (M := M) U
  let fN := moduleToRawOpenSection (R := R) (M := N) U
  let fMN := moduleToRawOpenSection (R := R) (M := M ⊗[R] N) U
  have hM : IsLocalizedModule S fM := by
    dsimp [fM, moduleToRawOpenSection, U, S]
    infer_instance
  have hN : IsLocalizedModule S fN := by
    dsimp [fN, moduleToRawOpenSection, U, S]
    infer_instance
  have hMN : IsLocalizedModule S fMN := by
    dsimp [fMN, moduleToRawOpenSection, U, S]
    infer_instance
  letI : IsLocalizedModule S fM := hM
  letI : IsLocalizedModule S fN := hN
  letI : IsLocalizedModule S fMN := hMN
  let eT := IsLocalization.moduleTensorEquiv S T Γ(M, U) Γ(N, U)
  let fR := TensorProduct.map fM fN
  let fT : M ⊗[R] N →ₗ[R] Γ(M, U) ⊗[T] Γ(N, U) :=
    (eT.symm.restrictScalars R).comp fR
  have hT : IsLocalizedModule S fT := by
    haveI : IsLocalizedModule S fR := inferInstance
    exact IsLocalizedModule.of_linearEquiv S fR (eT.symm.restrictScalars R)
  let eR := IsLocalizedModule.linearEquiv S fT fMN
  let hTower : IsScalarTower R T (Γ(M, U) ⊗[T] Γ(N, U)) := inferInstance
  exact eR.extendScalarsOfIsLocalization S T

set_option linter.style.haveILetI false in
theorem basicOpenTensorSectionsLinearIso_eq_raw (f : R) :
    (basicOpenTensorSectionsLinearIso (R := R) (M := M) (N := N) f).toLinearMap =
      rawOpenTensorSectionMap (R := R) (M := M) (N := N)
        (PrimeSpectrum.basicOpen f) := by
  let U := PrimeSpectrum.basicOpen f
  let T : Type u := Γ(R, U)
  let S := Submonoid.powers (f : R)
  letI : IsLocalization.Away f T := inferInstanceAs (IsLocalization.Away f Γ(R, U))
  let fM := moduleToRawOpenSection (R := R) (M := M) U
  let fN := moduleToRawOpenSection (R := R) (M := N) U
  let fMN := moduleToRawOpenSection (R := R) (M := M ⊗[R] N) U
  let eT := IsLocalization.moduleTensorEquiv S T Γ(M, U) Γ(N, U)
  let fR := TensorProduct.map fM fN
  let fT : M ⊗[R] N →ₗ[R] Γ(M, U) ⊗[T] Γ(N, U) :=
    (eT.symm.restrictScalars R).comp fR
  have hM : IsLocalizedModule S fM := by
    dsimp [fM, moduleToRawOpenSection, U, S]
    infer_instance
  have hN : IsLocalizedModule S fN := by
    dsimp [fN, moduleToRawOpenSection, U, S]
    infer_instance
  have hMN : IsLocalizedModule S fMN := by
    dsimp [fMN, moduleToRawOpenSection, U, S]
    infer_instance
  letI : IsLocalizedModule S fM := hM
  letI : IsLocalizedModule S fN := hN
  letI : IsLocalizedModule S fMN := hMN
  have hT : IsLocalizedModule S fT := by
    haveI : IsLocalizedModule S fR := inferInstance
    exact IsLocalizedModule.of_linearEquiv S fR (eT.symm.restrictScalars R)
  letI : IsLocalizedModule S fT := hT
  have heq : (basicOpenTensorSectionsLinearIso
      (R := R) (M := M) (N := N) f).toLinearMap.restrictScalars R =
      (rawOpenTensorSectionMap (R := R) (M := M) (N := N) U).restrictScalars R := by
    apply IsLocalizedModule.ext S fT (fun s ↦ hMN.map_units s)
    apply TensorProduct.ext'
    intro m n
    have hfT : fT (m ⊗ₜ[R] n) = fM m ⊗ₜ[T] fN n := by
      simp [fT, fR, eT, IsLocalization.moduleTensorEquiv,
        TensorProduct.equivOfCompatibleSMul]
    change IsLocalizedModule.linearEquiv S fT fMN (fT (m ⊗ₜ[R] n)) =
      rawOpenTensorSectionMap U (fT (m ⊗ₜ[R] n))
    rw [hfT, rawOpenTensorSectionMap_tmul,
      rawOpenTensorSection_moduleToRawOpenSection]
    exact IsLocalizedModule.linearEquiv_apply S fT fMN (m ⊗ₜ[R] n)
  apply LinearMap.ext
  intro z
  exact congrArg (fun g : _ →ₗ[R] _ => g z) heq

theorem rawOpenTensorModuleCatApp_isIso (f : R) :
    IsIso (rawOpenTensorModuleCatApp (R := R) (M := M) (N := N)
      (PrimeSpectrum.basicOpen f)) := by
  let U := PrimeSpectrum.basicOpen f
  let T := Γ(R, U)
  let e := basicOpenTensorSectionsLinearIso
    (R := R) (M := M) (N := N) f
  let i := e.toModuleIso
  have h : rawOpenTensorModuleCatApp (R := R) (M := M) (N := N) U = i.hom := by
    apply ModuleCat.hom_ext
    change rawOpenTensorSectionMap (R := R) (M := M) (N := N) U = e.toLinearMap
    exact (basicOpenTensorSectionsLinearIso_eq_raw
      (R := R) (M := M) (N := N) f).symm
  rw [h]
  exact Iso.isIso_hom i


set_option backward.isDefEq.respectTransparency false in
noncomputable def rawOpenTensorPresheafHom :
    PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (associatedModulePresheaf (R := R) M)
        (associatedModulePresheaf (R := R) N) ⟶
      associatedModulePresheaf (R := R) (M ⊗[R] N) := by
  refine PresheafOfModulesOfCommRing.homMk
    (app := fun X ↦ rawOpenTensorModuleCatApp (R := R) X.unop) ?_
  intro X Y f
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_comp, ModuleCat.hom_comp]
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul s t =>
      rw [LinearMap.comp_apply]
      erw [PresheafOfModulesOfCommRing.Monoidal.tensorObj_map_tmul]
      simp only [associatedModulePresheaf_map_op_apply]
      erw [rawOpenTensorModuleCatApp_tmul]
  | add z z' hz hz' =>
      simp only [LinearMap.comp_apply, map_add, hz, hz']

/-- The pointwise tensor presheaf map is an isomorphism at every principal open. -/
theorem rawOpenTensorPresheafHom_app_isIso (f : R) :
    IsIso ((rawOpenTensorPresheafHom (R := R) (M := M) (N := N)).app
      (Opposite.op (PrimeSpectrum.basicOpen f))) :=
  rawOpenTensorModuleCatApp_isIso (R := R) (M := M) (N := N) f

section Sheafification

open Opposite

variable {A : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism on the basic-open components of a presheaf morphism
becomes an isomorphism after module sheafification. -/
theorem isIso_sheafification_of_basicOpen_isIso
    {B : TopCat.Sheaf RingCat.{u} (Spec A)} {P Q : PresheafOfModules B.obj}
    (a : P ⟶ Q) (h : ∀ f : A, IsIso (a.app (op (PrimeSpectrum.basicOpen f)))) :
    IsIso ((PresheafOfModules.sheafification (𝟙 B.obj)).map a) := by
  let J := Opens.grothendieckTopology (Spec A)
  let F := PresheafOfModules.toPresheaf.{u} B.obj
  let b := F.map a
  have hbij (f : A) : Function.Bijective (b.app (op (PrimeSpectrum.basicOpen f))) := by
    let U := op (PrimeSpectrum.basicOpen f)
    let T : ModuleCat.{u} (B.obj.obj U) ⥤ AddCommGrpCat.{u} := forget₂ _ _
    have ha := (T.mapIso (@asIso _ _ _ _ (a.app U) (h f))).isIso_hom
    exact ConcreteCategory.bijective_of_isIso (T.map (a.app U))
  suffices hh : IsIso ((presheafToSheaf J AddCommGrpCat).map b) by
    have h' : IsIso ((SheafOfModules.toSheaf.{u} B).map
        ((PresheafOfModules.sheafification (𝟙 B.obj)).map a)) := hh
    exact isIso_of_reflects_iso _ (SheafOfModules.toSheaf.{u} B)
  apply (J.W_iff b).mp
  apply (J.W_iff_isLocallyBijective b).mpr
  constructor
  · constructor
    intro U s t hst
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨W, ⟨_, ⟨f, rfl⟩, rfl⟩, hxW, hWU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.unop.2
    let i : PrimeSpectrum.basicOpen f ⟶ U.unop := homOfLE hWU
    refine ⟨_, i, ?_, hxW⟩
    apply (hbij f).1
    exact (NatTrans.naturality_apply b i.op s).trans
      ((congrArg ((F.obj Q).map i.op) hst).trans (NatTrans.naturality_apply b i.op t).symm)
  · constructor
    intro U s
    rw [Opens.mem_grothendieckTopology]
    intro x hx
    obtain ⟨W, ⟨_, ⟨f, rfl⟩, rfl⟩, hxW, hWU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx U.2
    let i : PrimeSpectrum.basicOpen f ⟶ U := homOfLE hWU
    exact ⟨_, i, (hbij f).2 (Q.presheaf.map i.op s), hxW⟩

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.12(i). The sheafification of the pointwise tensor presheaf of two
associated module sheaves is canonically associated to the tensor of the modules. -/
noncomputable def tildeSheafTensorIso :
    (PresheafOfModules.sheafification (𝟙 (Spec (CommRingCat.of R)).ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.Monoidal.tensorObj
        (associatedModulePresheaf (R := R) M) (associatedModulePresheaf (R := R) N)) ≅
        tilde (ModuleCat.of (CommRingCat.of R) (M ⊗[R] N)) := by
  let A := CommRingCat.of R
  let B := (Spec A).ringCatSheaf
  let P : (Spec A).PresheafOfModules :=
    PresheafOfModulesOfCommRing.Monoidal.tensorObj
      (associatedModulePresheaf (R := R) M) (associatedModulePresheaf (R := R) N)
  let Q := tilde (ModuleCat.of A (M ⊗[R] N))
  let t : P ⟶ Q.val := rawOpenTensorPresheafHom (R := R) (M := M) (N := N)
  let F := PresheafOfModules.sheafification (𝟙 B.obj)
  have h (f : A) : IsIso (t.app (op (PrimeSpectrum.basicOpen f))) :=
    rawOpenTensorModuleCatApp_isIso (R := R) (M := M) (N := N) f
  have ht : IsIso (F.map t) := isIso_sheafification_of_basicOpen_isIso t h
  let E := PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)
  exact @asIso _ _ _ _ (F.map t) ht ≪≫
    (show F.obj Q.val ≅ Q from asIso (E.counit.app Q))

end Sheafification

end PointwiseTensor

end ProjectSinthome.EGAI.AssociatedSheaf
