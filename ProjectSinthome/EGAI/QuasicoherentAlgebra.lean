module

public import ProjectSinthome.EGAI.AffineAlgebra
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization

/-! Reconstruction of quasi-coherent affine algebra sheaves in EGA I.1.4.3. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

section AlgebraSections

variable {R : CommRingCat.{u}} (B : TopCat.Sheaf CommRingCat.{u} (Spec R))
  (σ : (Spec R).sheaf ⟶ B)

noncomputable abbrev underlyingRingSheaf : TopCat.Sheaf RingCat.{u} (Spec R) :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).obj B

noncomputable abbrev toUnderlyingRingSheaf :
    (Spec R).ringCatSheaf ⟶ underlyingRingSheaf B :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map σ

noncomputable abbrev underlyingStructureModule : (Spec R).Modules :=
  (SheafOfModules.restrictScalars (toUnderlyingRingSheaf B σ)).obj
    (SheafOfModules.unit (underlyingRingSheaf B))

noncomputable abbrev globalAlgebraMap : R ⟶ B.obj.obj (op ⊤) :=
  (Scheme.ΓSpecIso R).inv ≫ σ.hom.app (op ⊤)

noncomputable abbrev algebraSectionMap (U : (Spec R).Opens) :
    R ⟶ B.obj.obj (op U) :=
  globalAlgebraMap B σ ≫ B.obj.map U.leTop.op

set_option backward.isDefEq.respectTransparency false in
theorem algebraSectionMap_eq (U : (Spec R).Opens) :
    algebraSectionMap B σ U =
      (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op ≫ σ.hom.app (op U) := by
  let i : op (⊤ : (Spec R).Opens) ⟶ op U := U.leTop.op
  change ((Scheme.ΓSpecIso R).inv ≫ σ.hom.app (op ⊤)) ≫ B.obj.map i =
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).sheaf.obj.map i ≫ σ.hom.app (op U)
  rw [Category.assoc, σ.hom.naturality i]

set_option backward.isDefEq.respectTransparency false in
theorem algebraSectionMap_isUnit (f : R) :
    IsUnit (algebraSectionMap B σ (PrimeSpectrum.basicOpen f) f) := by
  rw [algebraSectionMap_eq B σ]
  exact (IsLocalization.Away.algebraMap_isUnit (S := Γ(Spec R, PrimeSpectrum.basicOpen f)) f).map
    (σ.hom.app (op (PrimeSpectrum.basicOpen f))).hom

noncomputable abbrev affineCommAlgebraSheaf {S : CommRingCat.{u}} (φ : R ⟶ S) :
    TopCat.Sheaf CommRingCat.{u} (Spec R) :=
  ((Opens.map (Spec.map φ).base).sheafPushforwardContinuous _ _ _).obj (Spec S).sheaf

noncomputable abbrev affineCommAlgebraSheafHom {S : CommRingCat.{u}} (φ : R ⟶ S) :
    (Spec R).sheaf ⟶ affineCommAlgebraSheaf φ :=
  ⟨(Spec.map φ).c⟩

private noncomputable def underlyingStructureScalar (U : (Spec R).Opens)
    (r : R) (x : B.obj.obj (op U)) : B.obj.obj (op U) := by
  let m : Γ(underlyingStructureModule B σ, U) := x
  exact (r • m : Γ(underlyingStructureModule B σ, U))

set_option backward.isDefEq.respectTransparency false in
private theorem underlyingStructureScalar_eq (U : (Spec R).Opens) (r : R) (x : B.obj.obj (op U)) :
    underlyingStructureScalar B σ U r x = algebraSectionMap B σ U r * x := by
  rw [algebraSectionMap_eq B σ]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem isLocalization_of_quasicoherent_algebra
    (hB : (underlyingStructureModule B σ).IsQuasicoherent) (f : R) :
    let U := PrimeSpectrum.basicOpen f
    let _ := (B.obj.map U.leTop.op).hom.toAlgebra
    IsLocalization.Away (globalAlgebraMap B σ f) (B.obj.obj (op U)) := by
  let U := PrimeSpectrum.basicOpen f
  let _ := (B.obj.map U.leTop.op).hom.toAlgebra
  let τ := globalAlgebraMap B σ
  let res := ((modulesSpecToSheaf.obj (underlyingStructureModule B σ)).obj.map U.leTop.op).hom
  have hl : IsLocalizedModule (Submonoid.powers f) res :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mp
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp hB) f
  change IsLocalization (.powers (τ f)) (B.obj.obj (op U))
  rw [isLocalization_iff]
  have hmap : (Submonoid.powers f).map τ.hom = Submonoid.powers (τ f) :=
    Submonoid.map_powers τ.hom f
  refine ⟨?_, ?_, ?_⟩
  · intro d
    obtain ⟨n, hn⟩ := d.property
    change IsUnit (B.obj.map U.leTop.op d)
    rw [← hn, map_pow]
    exact (algebraSectionMap_isUnit B σ f).pow n
  · intro z
    obtain ⟨⟨a, d⟩, h⟩ := IsLocalizedModule.surj (Submonoid.powers f) res z
    refine ⟨⟨a, ⟨τ d, hmap ▸ Submonoid.mem_map_of_mem τ.hom d.property⟩⟩, ?_⟩
    change underlyingStructureScalar B σ U d z = B.obj.map U.leTop.op a at h
    rw [underlyingStructureScalar_eq] at h
    exact (mul_comm _ _).trans h
  · intro a b hab
    change res a = res b at hab
    obtain ⟨d, hd⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers f) (f := res) hab
    refine ⟨⟨τ d, hmap ▸ Submonoid.mem_map_of_mem τ.hom d.property⟩, ?_⟩
    change underlyingStructureScalar B σ ⊤ d a = underlyingStructureScalar B σ ⊤ d b at hd
    have htop : algebraSectionMap B σ ⊤ = τ := by
      change τ ≫ B.obj.map (𝟙 _) = τ
      rw [B.obj.map_id, Category.comp_id]
    simpa only [underlyingStructureScalar_eq, htop] using hd

section CanonicalComparison

variable {S : CommRingCat.{u}} (φ : R ⟶ S)

noncomputable abbrev affineAlgebraSectionMap (U : (Spec R).Opens) :
    S ⟶ (affineCommAlgebraSheaf φ).obj.obj (op U) :=
  (Scheme.ΓSpecIso S).inv ≫
    (Spec S).presheaf.map (((Opens.map (Spec.map φ).base).obj U).leTop.op)

private theorem isLocalization_structure_sections (s : S) (V : (Spec S).Opens)
    (hV : V = PrimeSpectrum.basicOpen s) :
    letI := ((Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map V.leTop.op).hom.toAlgebra
    IsLocalization.Away s Γ(Spec S, V) := by
  let A : Algebra S Γ(Spec S, V) :=
    ((Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map V.leTop.op).hom.toAlgebra
  let A' : Algebra S Γ(Spec S, V) := inferInstanceAs
    (Algebra S ((Spec.structureSheaf S).obj.obj (op V)))
  have hA : A = A' := Algebra.algebra_ext _ _ (fun _ => rfl)
  change @IsLocalization S _ (.powers s) Γ(Spec S, V) _ A
  rw [hA]
  subst V
  exact inferInstanceAs (IsLocalization.Away s ((Spec.structureSheaf S).obj.obj
    (op (PrimeSpectrum.basicOpen s))))

theorem isLocalization_affine_sections (f : R) :
    let U := PrimeSpectrum.basicOpen f
    letI := (affineAlgebraSectionMap φ U).hom.toAlgebra
    IsLocalization.Away (φ f) ((affineCommAlgebraSheaf φ).obj.obj (op U)) :=
  isLocalization_structure_sections (φ f) _ (SpecMap_preimage_basicOpen φ f)

set_option backward.isDefEq.respectTransparency false in
theorem affineAlgebraSectionMap_naturality {U V : (Spec R).Opens} (i : V ⟶ U) :
    affineAlgebraSectionMap φ U ≫ (affineCommAlgebraSheaf φ).obj.map i.op =
      affineAlgebraSectionMap φ V := by
  change (Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map _ ≫
      (Spec S).presheaf.map (((Opens.map (Spec.map φ).base).map i).op) =
    (Scheme.ΓSpecIso S).inv ≫ (Spec S).presheaf.map _
  rw [← Functor.map_comp]
  rfl

end CanonicalComparison

set_option backward.isDefEq.respectTransparency false in
theorem affineCommAlgebraSheafHom_on_global {S : CommRingCat.{u}} (ψ : R ⟶ S)
    (U : (Spec R).Opens) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map U.leTop.op ≫
      (affineCommAlgebraSheafHom ψ).hom.app (op U) =
        ψ ≫ affineAlgebraSectionMap ψ U := by
  let i : op (⊤ : (Spec R).Opens) ⟶ op U := U.leTop.op
  have h : (Spec R).presheaf.map i ≫ (affineCommAlgebraSheafHom ψ).hom.app (op U) =
      (Spec.map ψ).appTop ≫ (Spec S).presheaf.map
        (((Opens.map (Spec.map ψ).base).obj U).leTop.op) := by
    change (Spec R).sheaf.obj.map i ≫ (affineCommAlgebraSheafHom ψ).hom.app (op U) = _
    rw [(affineCommAlgebraSheafHom ψ).hom.naturality i]
    rfl
  rw [h, affineAlgebraSectionMap, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]

end AlgebraSections

section AlgebraMorphisms

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)
  (B : TopCat.Sheaf CommRingCat.{u} (Spec R)) (σ : (Spec R).sheaf ⟶ B)

local notation "A" => affineCommAlgebraSheaf φ
local notation "D" => PrimeSpectrum.basicOpen

section Construct

variable (χ : S ⟶ B.obj.obj (op ⊤)) (hχ : φ ≫ χ = globalAlgebraMap B σ)

include hχ in
set_option backward.isDefEq.respectTransparency false in
private theorem algHomBasicOpen_isUnit (f : R) :
    IsUnit ((χ ≫ B.obj.map (D f).leTop.op) (φ f)) := by
  have h := algebraSectionMap_isUnit B σ f
  change IsUnit (B.obj.map (D f).leTop.op (χ (φ f)))
  rw [show χ (φ f) = globalAlgebraMap B σ f from DFunLike.congr_fun
    (CommRingCat.hom_ext_iff.mp hχ) f]
  exact h

set_option backward.isDefEq.respectTransparency false in
private noncomputable def algHomBasicOpen (f : R) :
    (A).obj.obj (op (D f)) ⟶ B.obj.obj (op (D f)) := by
  let _ := (affineAlgebraSectionMap φ (D f)).hom.toAlgebra
  have h := isLocalization_affine_sections φ f
  exact CommRingCat.ofHom (R := (A).obj.obj (op (D f)))
    (S := B.obj.obj (op (D f)))
    (IsLocalization.Away.lift (S := (A).obj.obj (op (D f))) (φ f)
      (g := (χ ≫ B.obj.map (D f).leTop.op).hom)
      (algHomBasicOpen_isUnit φ B σ χ hχ f))

set_option backward.isDefEq.respectTransparency false in
private theorem algHomBasicOpen_on_global (f : R) :
    affineAlgebraSectionMap φ (D f) ≫ algHomBasicOpen φ B σ χ hχ f =
      χ ≫ B.obj.map (D f).leTop.op := by
  let _ := (affineAlgebraSectionMap φ (D f)).hom.toAlgebra
  have h := isLocalization_affine_sections φ f
  exact CommRingCat.hom_ext (RingHom.ext fun a =>
    IsLocalization.Away.lift_eq (S := (A).obj.obj (op (D f))) (φ f)
      (algHomBasicOpen_isUnit φ B σ χ hχ f) a)

set_option backward.isDefEq.respectTransparency false in
private theorem algHomBasicOpen_naturality (f g : R) (i : D g ⟶ D f) :
    (A).obj.map i.op ≫ algHomBasicOpen φ B σ χ hχ g =
      algHomBasicOpen φ B σ χ hχ f ≫ B.obj.map i.op := by
  let _ := (affineAlgebraSectionMap φ (D f)).hom.toAlgebra
  have hloc := isLocalization_affine_sections φ f
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (.powers (φ f))
  change (affineAlgebraSectionMap φ (D f) ≫
    (A).obj.map i.op ≫ algHomBasicOpen φ B σ χ hχ g).hom =
      (affineAlgebraSectionMap φ (D f) ≫ algHomBasicOpen φ B σ χ hχ f ≫ B.obj.map i.op).hom
  rw [← Category.assoc, affineAlgebraSectionMap_naturality, algHomBasicOpen_on_global,
    ← Category.assoc, algHomBasicOpen_on_global, Category.assoc, ← Functor.map_comp]
  congr 3

set_option backward.isDefEq.respectTransparency false in
private noncomputable def algHomOnBasis :
    (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙ (A).obj ⟶
      (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙ B.obj where
  app f := algHomBasicOpen φ B σ χ hχ f.unop
  naturality {f g} i := algHomBasicOpen_naturality φ B σ χ hχ f.unop g.unop i.unop.hom

/-- Extend an algebra map on global sections to a morphism from the associated
algebra sheaf. -/
noncomputable def affineAlgebraMorphismFromGlobal : A ⟶ B :=
  ⟨TopCat.Sheaf.restrictHomEquivHom _ _ PrimeSpectrum.isBasis_basic_opens
    (algHomOnBasis φ B σ χ hχ)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraMorphismFromGlobal_app_basicOpen (f : R) :
    (affineAlgebraMorphismFromGlobal φ B σ χ hχ).hom.app (op (D f)) =
      algHomBasicOpen φ B σ χ hχ f := by
  change (TopCat.Sheaf.restrictHomEquivHom (A).obj B PrimeSpectrum.isBasis_basic_opens
    (algHomOnBasis φ B σ χ hχ)).app (op (D f)) = _
  exact TopCat.Sheaf.extend_hom_app (A).obj B PrimeSpectrum.isBasis_basic_opens
    (algHomOnBasis φ B σ χ hχ) f

set_option backward.isDefEq.respectTransparency false in
theorem affineAlgebraMorphismFromGlobal_comm :
    affineCommAlgebraSheafHom φ ≫ affineAlgebraMorphismFromGlobal φ B σ χ hχ = σ := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  change (affineCommAlgebraSheafHom φ).hom.app (op (D f)) ≫
    (affineAlgebraMorphismFromGlobal φ B σ χ hχ).hom.app (op (D f)) = σ.hom.app (op (D f))
  rw [affineAlgebraMorphismFromGlobal_app_basicOpen]
  let U : (Spec R).Opens := D f
  let j : op (⊤ : (Spec R).Opens) ⟶ op U := U.leTop.op
  let i : R ⟶ (Spec R).presheaf.obj (op U) :=
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map j
  have hepi : Epi i := show Epi (CommRingCat.ofHom (algebraMap R
      ((Spec.structureSheaf R).obj.obj (op U)))) from inferInstance
  apply (cancel_epi i).mp
  change i ≫ (affineCommAlgebraSheafHom φ).hom.app (op (D f)) ≫
      algHomBasicOpen φ B σ χ hχ f = i ≫ σ.hom.app (op (D f))
  rw [← Category.assoc i, show i ≫ (affineCommAlgebraSheafHom φ).hom.app (op (D f)) =
    φ ≫ affineAlgebraSectionMap φ (D f) from affineCommAlgebraSheafHom_on_global φ (D f),
    Category.assoc, algHomBasicOpen_on_global, ← Category.assoc, hχ]
  exact algebraSectionMap_eq B σ (D f)

end Construct

set_option backward.isDefEq.respectTransparency false in
/-- The locally constructed algebra sheaf map restricts to the specified global map. -/
theorem affineAlgebraMorphismFromGlobal_appTop
    (χ : S ⟶ B.obj.obj (op ⊤)) (hχ : φ ≫ χ = globalAlgebraMap B σ) :
    affineAlgebraSectionMap φ ⊤ ≫
        (affineAlgebraMorphismFromGlobal φ B σ χ hχ).hom.app (op ⊤) = χ := by
  have h := algHomBasicOpen_on_global φ B σ χ hχ 1
  rw [← affineAlgebraMorphismFromGlobal_app_basicOpen] at h
  let U : (Spec R).Opens := D (1 : R)
  change affineAlgebraSectionMap φ U ≫
    (affineAlgebraMorphismFromGlobal φ B σ χ hχ).hom.app (op U) = χ ≫ B.obj.map U.leTop.op at h
  have hTop : U = ⊤ := PrimeSpectrum.basicOpen_one
  rw [hTop] at h
  have ht : B.obj.map (⊤ : (Spec R).Opens).leTop.op = 𝟙 _ := B.obj.map_id _
  exact h.trans ((congrArg (fun l => χ ≫ l) ht).trans (Category.comp_id χ))

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraSheafHom_ext_on_global {a b : A ⟶ B}
    (h : a.hom.app (op ⊤) = b.hom.app (op ⊤)) : a = b := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  let U : (Spec R).Opens := D f
  let _ := (affineAlgebraSectionMap φ U).hom.toAlgebra
  have hl := isLocalization_affine_sections φ f
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext (.powers (φ f))
  change (affineAlgebraSectionMap φ U ≫ a.hom.app (op U)).hom =
    (affineAlgebraSectionMap φ U ≫ b.hom.app (op U)).hom
  let i : op (⊤ : (Spec R).Opens) ⟶ op U := U.leTop.op
  have hn : affineAlgebraSectionMap φ ⊤ ≫ (A).obj.map i = affineAlgebraSectionMap φ U :=
    affineAlgebraSectionMap_naturality φ U.leTop
  have ha := a.hom.naturality i
  have hb := b.hom.naturality i
  let q := affineAlgebraSectionMap φ ⊤
  have e : (q ≫ (A).obj.map i) ≫ a.hom.app (op U) =
      (q ≫ (A).obj.map i) ≫ b.hom.app (op U) := by
    simp only [Category.assoc, ha, hb, h]
  exact congrArg CommRingCat.Hom.hom ((congrArg (fun p => p ≫ a.hom.app (op U)) hn.symm).trans
    (e.trans (congrArg (fun p => p ≫ b.hom.app (op U)) hn)))

set_option backward.isDefEq.respectTransparency false in
/-- An algebra sheaf associated to an algebra maps to another sheaf of
algebras by a unique extension of a map on global sections. -/
noncomputable def affineAlgebraHomEquiv :
    (Under.mk (affineCommAlgebraSheafHom φ) ⟶ Under.mk σ) ≃
      (Under.mk φ ⟶ Under.mk (globalAlgebraMap B σ)) where
  toFun a := Under.homMk (affineAlgebraSectionMap φ ⊤ ≫ a.right.hom.app (op ⊤)) (by
    change φ ≫ affineAlgebraSectionMap φ ⊤ ≫ a.right.hom.app (op ⊤) = _
    have h := affineCommAlgebraSheafHom_on_global φ ⊤
    change (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (𝟙 _) ≫
      (affineCommAlgebraSheafHom φ).hom.app (op ⊤) = _ at h
    rw [(Spec R).presheaf.map_id, Category.id_comp] at h
    have ha : (affineCommAlgebraSheafHom φ).hom.app (op ⊤) ≫ a.right.hom.app (op ⊤) =
        σ.hom.app (op ⊤) := congrArg (fun b => b.hom.app (op (⊤ : (Spec R).Opens))) (Under.w a)
    rw [← Category.assoc, ← h, Category.assoc, ha]
    rfl)
  invFun χ :=
    Under.homMk (affineAlgebraMorphismFromGlobal φ B σ χ.right (Under.w χ))
      (affineAlgebraMorphismFromGlobal_comm φ B σ χ.right (Under.w χ))
  left_inv a := by
    apply Under.UnderMorphism.ext
    apply affineAlgebraSheafHom_ext_on_global φ B
    let χ := affineAlgebraSectionMap φ ⊤ ≫ a.right.hom.app (op (⊤ : (Spec R).Opens))
    have ht : Epi (affineAlgebraSectionMap φ ⊤) :=
      show Epi (Scheme.ΓSpecIso S).inv from inferInstance
    apply (cancel_epi (affineAlgebraSectionMap φ ⊤)).mp
    exact affineAlgebraMorphismFromGlobal_appTop φ B σ χ _
  right_inv χ := by
    apply Under.UnderMorphism.ext
    exact affineAlgebraMorphismFromGlobal_appTop φ B σ χ.right (Under.w χ)

set_option backward.isDefEq.respectTransparency false in
/-- Taking the global algebra map of a sheaf morphism commutes with postcomposition. -/
theorem affineAlgebraHomEquiv_naturality_right
    {B' : TopCat.Sheaf CommRingCat.{u} (Spec R)} {σ' : (Spec R).sheaf ⟶ B'}
    (f : Under.mk (affineCommAlgebraSheafHom φ) ⟶ Under.mk σ)
    (g : Under.mk σ ⟶ Under.mk σ') :
    (affineAlgebraHomEquiv φ B' σ' (f ≫ g)).right =
      (affineAlgebraHomEquiv φ B σ f).right ≫ g.right.hom.app (op ⊤) := by
  change affineAlgebraSectionMap φ ⊤ ≫
    (f.right.hom.app (op ⊤) ≫ g.right.hom.app (op ⊤)) = _
  exact (Category.assoc _ _ _).symm


section AssociatedAlgebraMorphisms

variable {T : CommRingCat.{u}} (ψ : R ⟶ T) (χ : S ⟶ T)

set_option backward.isDefEq.respectTransparency false in
/-- The structure map on global sections of an associated algebra is the given
algebra structure followed by the canonical identification with global sections. -/
theorem globalAlgebraMap_affine :
    globalAlgebraMap (affineCommAlgebraSheaf ψ) (affineCommAlgebraSheafHom ψ) =
      ψ ≫ affineAlgebraSectionMap ψ ⊤ := by
  have h := affineCommAlgebraSheafHom_on_global ψ ⊤
  change (Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (𝟙 _) ≫
    (affineCommAlgebraSheafHom ψ).hom.app (op ⊤) = _ at h
  rw [(Spec R).presheaf.map_id, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The map between associated algebra sheaves induced by a map of algebras. -/
noncomputable def associatedAlgebraSheafMap (h : φ ≫ χ = ψ) :
    Under.mk (affineCommAlgebraSheafHom φ) ⟶ Under.mk (affineCommAlgebraSheafHom ψ) :=
  (affineAlgebraHomEquiv φ (affineCommAlgebraSheaf ψ) (affineCommAlgebraSheafHom ψ)).symm
    (Under.homMk (χ ≫ affineAlgebraSectionMap ψ ⊤)
      (by
        change φ ≫ χ ≫ affineAlgebraSectionMap ψ ⊤ =
          globalAlgebraMap (affineCommAlgebraSheaf ψ) (affineCommAlgebraSheafHom ψ)
        rw [globalAlgebraMap_affine, ← Category.assoc, h]))

set_option backward.isDefEq.respectTransparency false in
theorem associatedAlgebraSheafMap_on_global (h : φ ≫ χ = ψ) :
    affineAlgebraSectionMap φ ⊤ ≫ (associatedAlgebraSheafMap φ ψ χ h).right.hom.app (op ⊤) =
      χ ≫ affineAlgebraSectionMap ψ ⊤ := by
  let e := affineAlgebraHomEquiv φ (affineCommAlgebraSheaf ψ) (affineCommAlgebraSheafHom ψ)
  exact congrArg Under.Hom.right (e.apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
/-- An isomorphism of algebras over the base induces an isomorphism of associated sheaves. -/
noncomputable def associatedAlgebraSheafIso (e : S ≅ T) (h : φ ≫ e.hom = ψ) :
    Under.mk (affineCommAlgebraSheafHom φ) ≅ Under.mk (affineCommAlgebraSheafHom ψ) := by
  have h' : ψ ≫ e.inv = φ := by rw [← h, Category.assoc, e.hom_inv_id, Category.comp_id]
  let f := associatedAlgebraSheafMap φ ψ e.hom h
  let g := associatedAlgebraSheafMap ψ φ e.inv h'
  refine ⟨f, g, ?_, ?_⟩
  · apply Under.UnderMorphism.ext
    apply affineAlgebraSheafHom_ext_on_global φ (affineCommAlgebraSheaf φ)
    have : Epi (affineAlgebraSectionMap φ ⊤) :=
      show Epi (Scheme.ΓSpecIso S).inv from inferInstance
    apply (cancel_epi (affineAlgebraSectionMap φ ⊤)).mp
    change affineAlgebraSectionMap φ ⊤ ≫ (f.right.hom.app (op ⊤) ≫ g.right.hom.app (op ⊤)) =
      affineAlgebraSectionMap φ ⊤ ≫ 𝟙 _
    rw [← Category.assoc, associatedAlgebraSheafMap_on_global,
      Category.assoc, associatedAlgebraSheafMap_on_global, ← Category.assoc, e.hom_inv_id,
      Category.id_comp, Category.comp_id]
  · apply Under.UnderMorphism.ext
    apply affineAlgebraSheafHom_ext_on_global ψ (affineCommAlgebraSheaf ψ)
    have : Epi (affineAlgebraSectionMap ψ ⊤) :=
      show Epi (Scheme.ΓSpecIso T).inv from inferInstance
    apply (cancel_epi (affineAlgebraSectionMap ψ ⊤)).mp
    change affineAlgebraSectionMap ψ ⊤ ≫ (g.right.hom.app (op ⊤) ≫ f.right.hom.app (op ⊤)) =
      affineAlgebraSectionMap ψ ⊤ ≫ 𝟙 _
    rw [← Category.assoc, associatedAlgebraSheafMap_on_global,
      Category.assoc, associatedAlgebraSheafMap_on_global, ← Category.assoc, e.inv_hom_id,
      Category.id_comp, Category.comp_id]

end AssociatedAlgebraMorphisms

end AlgebraMorphisms

section Reconstruction

variable {R : CommRingCat.{u}} (B : TopCat.Sheaf CommRingCat.{u} (Spec R))
  (σ : (Spec R).sheaf ⟶ B)

local notation "φ" => globalAlgebraMap B σ
local notation "A" => affineCommAlgebraSheaf φ
local notation "D" => PrimeSpectrum.basicOpen

/-- The comparison from the algebra sheaf associated to the global section algebra. -/
noncomputable def affineAlgebraFromGlobalSections : A ⟶ B :=
  affineAlgebraMorphismFromGlobal φ B σ (𝟙 _) (Category.comp_id _)

/-- The reconstruction comparison respects the structure sheaf action. -/
theorem affineAlgebraFromGlobalSections_comm :
    affineCommAlgebraSheafHom φ ≫ affineAlgebraFromGlobalSections B σ = σ :=
  affineAlgebraMorphismFromGlobal_comm φ B σ (𝟙 _) (Category.comp_id _)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.4.3, an algebra sheaf whose underlying module is quasi-coherent is
associated to its algebra of global sections. -/
theorem isIso_affineAlgebraFromGlobalSections
    (hB : (underlyingStructureModule B σ).IsQuasicoherent) :
    IsIso (affineAlgebraFromGlobalSections B σ) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
  intro f
  rw [show (affineAlgebraFromGlobalSections B σ).hom.app (op (D f)) =
    algHomBasicOpen φ B σ (𝟙 _) (Category.comp_id _) f from
    affineAlgebraMorphismFromGlobal_app_basicOpen φ B σ (𝟙 _) (Category.comp_id _) f]
  let _ := (affineAlgebraSectionMap φ (D f)).hom.toAlgebra
  let _ := (B.obj.map (D f).leTop.op).hom.toAlgebra
  have hA := isLocalization_affine_sections φ f
  have hB' := isLocalization_of_quasicoherent_algebra B σ hB f
  let e := IsLocalization.algEquiv (.powers (φ f)) ((A).obj.obj (op (D f))) (B.obj.obj (op (D f)))
  have hglobal := algHomBasicOpen_on_global φ B σ (𝟙 _) (Category.comp_id _) f
  rw [Category.id_comp] at hglobal
  have he : (algHomBasicOpen φ B σ (𝟙 _) (Category.comp_id _) f).hom = e.toRingEquiv.toRingHom := by
    apply IsLocalization.ringHom_ext (.powers (φ f))
    apply RingHom.ext
    intro a
    exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      hglobal) a).trans (e.commutes a).symm
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  change Function.Bijective (algHomBasicOpen φ B σ (𝟙 _) (Category.comp_id _) f).hom
  rw [he]
  exact e.bijective

end Reconstruction

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
