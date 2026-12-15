module

public import ProjectSinthome.EGAI.QuasicoherentAlgebra
public import ProjectSinthome.EGAI.CoherentModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

/-! Colimits and exactness of modules over associated algebra sheaves. -/

public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  {B D : Sheaf J RingCat.{u}} [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {K : Type u} [Category.{u} K]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private theorem toSheaf_preservesColimit (X : K ⥤ SheafOfModules.{u} B) :
    PreservesColimit X (SheafOfModules.toSheaf B) := by
  let T := PresheafOfModules.sheafification.{u} (𝟙 B.obj)
  let F := SheafOfModules.toSheaf.{u} B
  let Y := X ⋙ SheafOfModules.forget B
  let e : Y ⋙ T ≅ X := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft X (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)).counit) ≪≫
    Functor.rightUnitor X
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 B.obj)
  have hT : PreservesColimitsOfSize.{u, u} T := adj.leftAdjoint_preservesColimits
  have hTF : PreservesColimit Y (T ⋙ F) :=
    preservesColimit_of_natIso _ (PresheafOfModules.sheafificationCompToSheaf (𝟙 B.obj)).symm
  have h : PreservesColimit (Y ⋙ T) F := preservesColimit_of_preserves_colimit_cocone
    (isColimitOfPreserves T (colimit.isColimit Y)) (isColimitOfPreserves (T ⋙ F) (colimit.isColimit Y))
  exact preservesColimit_of_iso_diagram F e

/-- Restricting scalars along a map of sheaves of rings preserves colimits.
The underlying colimits are computed by sheafifying colimits of additive presheaves. -/
theorem restrictScalars_preservesColimitsOfSize (α : B ⟶ D) :
    PreservesColimitsOfSize.{u, u} (SheafOfModules.restrictScalars.{u} α) where
  preservesColimitsOfShape {K} _ := ⟨fun {X} => by
    let F := SheafOfModules.restrictScalars.{u} α
    let G := SheafOfModules.toSheaf.{u} B
    have hG := toSheaf_preservesColimit (X ⋙ F)
    have hR : ReflectsColimit (X ⋙ F) G :=
      reflectsColimit_of_reflectsIsomorphisms _ _
    constructor
    intro c hc
    refine ⟨isColimitOfReflects G ?_⟩
    have hD := toSheaf_preservesColimit X
    exact isColimitOfPreserves (SheafOfModules.toSheaf.{u} D) hc⟩

section Affine

open AlgebraicGeometry

variable {R : CommRingCat.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem affine_colimit_isQuasicoherent
    {L : Type w} [Category.{v} L] [HasColimitsOfShape L (ModuleCat.{u} R)]
    {X : L ⥤ (Spec R).Modules}
    (c : Cocone X) (hc : IsColimit c)
    (hX : ∀ k, (X.obj k).IsQuasicoherent) : c.pt.IsQuasicoherent := by
  let Γ := moduleSpecΓFunctor (R := R)
  let T := tilde.functor R
  have hT : PreservesColimitsOfSize.{v, w} T :=
    (tilde.adjunction (R := R)).leftAdjoint_preservesColimits
  let e : (X ⋙ Γ) ⋙ T ≅ X :=
    Functor.associator _ _ _ ≪≫ NatIso.ofComponents
      (fun k => by
        have h := hX k
        exact @asIso _ _ _ _ ((tilde.adjunction (R := R)).counit.app (X.obj k))
          (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (X.obj k)))
      (fun f => (tilde.adjunction (R := R)).counit.naturality (X.map f))
  let d := (isColimitOfPreserves T (colimit.isColimit (X ⋙ Γ)))
  exact (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (IsColimit.coconePointsIsoOfNatIso d hc e)
    (show (tilde (colimit (X ⋙ Γ))).IsQuasicoherent from inferInstance)

set_option backward.isDefEq.respectTransparency false in
theorem isQuasicoherent_of_map_presentation
    (F : SheafOfModules.{u} B ⥤ (Spec R).Modules) [F.Additive]
    [PreservesColimitsOfSize.{u, u} F] (hS : (F.obj (SheafOfModules.unit B)).IsQuasicoherent)
    {M : SheafOfModules.{u} B} (P : M.Presentation) : (F.obj M).IsQuasicoherent := by
  have hfree (I : Type u) : (F.obj (SheafOfModules.free I)).IsQuasicoherent :=
    affine_colimit_isQuasicoherent _ (isColimitOfPreserves F (SheafOfModules.isColimitFreeCofan I))
      (fun _ => hS)
  exact affine_colimit_isQuasicoherent (L := WalkingParallelPair) _
    (isColimitOfPreserves F P.isColimit) (by
    rintro (_ | _)
    · exact hfree P.relations.I
    · exact hfree P.generators.I)

end Affine

section AssociatedAlgebra

open AlgebraicGeometry

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

set_option backward.isDefEq.respectTransparency false in
theorem affineAlgebraModuleFunctor_preservesColimits :
    PreservesColimitsOfSize.{u, u} (affineAlgebraModuleFunctor φ) := by
  let F := affineAlgebraModuleFunctor φ
  let G := SheafOfModules.restrictScalars.{u} (affineAlgebraSheafHom φ)
  let H := SheafOfModules.toSheaf.{u} (Spec R).ringCatSheaf
  have hI : (G ⋙ H).ReflectsIsomorphisms := inferInstanceAs
    (SheafOfModules.toSheaf.{u} (affineAlgebraSheaf φ)).ReflectsIsomorphisms
  have hG : G.ReflectsIsomorphisms := reflectsIsomorphisms_of_comp G H
  have hGc : PreservesColimitsOfSize.{u, u} G :=
    restrictScalars_preservesColimitsOfSize (affineAlgebraSheafHom φ)
  have hGr : ReflectsColimitsOfSize.{u, u} G := reflectsColimits_of_reflectsIsomorphisms
  have hmodule : PreservesColimitsOfSize.{u, u} (ModuleCat.restrictScalars.{u} φ.hom) :=
    (ModuleCat.restrictCoextendScalarsAdj φ.hom).leftAdjoint_preservesColimits
  have htilde : PreservesColimitsOfSize.{u, u} (tilde.functor R) :=
    (tilde.adjunction (R := R)).leftAdjoint_preservesColimits
  have hF : PreservesColimitsOfSize.{u, u} (F ⋙ G) :=
    preservesColimits_of_natIso (affineAlgebraModuleRestrictScalarsIso φ).symm
  exact preservesColimits_of_reflects_of_preserves F G

set_option backward.isDefEq.respectTransparency false in
instance affineAlgebraModuleFunctor_additive : (affineAlgebraModuleFunctor φ).Additive := by
  let G := SheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map (Spec.map φ).base) (𝟙 (affineAlgebraSheaf φ))
  have hG : G.Additive := ⟨by intros; rfl⟩
  exact inferInstanceAs ((tilde.functor S ⋙ G).Additive)

set_option backward.isDefEq.respectTransparency false in
/-- Passing from modules to their associated affine algebra module sheaves
preserves exact sequences with the algebra action retained. -/
theorem affineAlgebraModuleFunctor_preservesHomology :
    (affineAlgebraModuleFunctor φ).PreservesHomology := by
  let F := affineAlgebraModuleFunctor φ
  have hF : PreservesColimitsOfSize.{u, u} F := affineAlgebraModuleFunctor_preservesColimits φ
  let G := SheafOfModules.pushforward.{u}
    (F := TopologicalSpace.Opens.map (Spec.map φ).base) (𝟙 (affineAlgebraSheaf φ))
  have hG : G.IsRightAdjoint := inferInstance
  have hT := (tilde.functor S).preservesFiniteLimits_of_preservesHomology
  have h : PreservesFiniteLimits ((tilde.functor S) ⋙ G) := inferInstance
  have hF' : PreservesFiniteLimits F := h
  exact F.preservesHomology_of_preservesMonos_and_cokernels

end AssociatedAlgebra

section GlobalSections

open AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.Scheme.Modules

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

local notation "A" => affineAlgebraSheaf φ
local notation "AC" => affineCommAlgebraSheaf φ
local notation "D" => PrimeSpectrum.basicOpen

set_option backward.isDefEq.respectTransparency false in
/-- A sheaf of modules over the associated algebra, regarded as a sheaf of
modules over the algebra of global sections. -/
@[expose]
noncomputable def affineAlgebraModulesToSheaf :
    SheafOfModules.{u} A ⥤ TopCat.Sheaf (ModuleCat.{u} S) (Spec R) := by
  let T : CommRingCat.{u} := (AC).obj.obj (op ⊤)
  let ρ : S →+* T := (affineAlgebraSectionMap φ ⊤).hom
  let Γ := SheafOfModules.forgetToSheafModuleCat A (op ⊤) (initialOpOfTerminal isTerminalTop)
  let F := ModuleCat.restrictScalars.{u} ρ
  have hF : F.IsRightAdjoint := (ModuleCat.extendRestrictScalarsAdj ρ).isRightAdjoint
  exact Γ ⋙ sheafCompose _ F

/-- Restriction of an associated algebra module to the affine structure sheaf. -/
noncomputable abbrev underlyingAffineModule
    (F : SheafOfModules.{u} A) : (Spec R).Modules :=
  (SheafOfModules.restrictScalars (affineAlgebraSheafHom φ)).obj F

set_option backward.isDefEq.respectTransparency false in
private theorem specModulesToSheaf_affineAlgebra_smul
    (F : SheafOfModules.{u} A) (U : (Spec R).Opens) (r : R)
    (x : (affineAlgebraModulesToSheaf φ |>.obj F).obj.obj (op U)) :
    let _ := φ.hom.toAlgebra
    let y : ((modulesSpecToSheaf.obj (underlyingAffineModule φ F)).obj.obj (op U)) := x
    r • y = (φ r • x :
      (affineAlgebraModulesToSheaf φ |>.obj F).obj.obj (op U)) := by
  let T := (A).obj.obj (op U)
  let x' : F.val.obj (op U) := x
  change (((Spec.map φ).c.app (op U)) (((Spec R).presheaf.map U.leTop.op)
    ((Scheme.ΓSpecIso R).inv r)) : T) • x' =
      (((A).obj.map U.leTop.op) (affineAlgebraSectionMap φ ⊤ (φ r)) : T) • x'
  congr 1
  exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp (affineCommAlgebraSheafHom_on_global φ U)) r).trans
    (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (affineAlgebraSectionMap_naturality φ U.leTop)) (φ r)).symm

set_option backward.isDefEq.respectTransparency false in
theorem isLocalizing_affineAlgebraModule (F : SheafOfModules.{u} A)
    (hF : (underlyingAffineModule φ F).IsQuasicoherent) (f : R) :
    IsLocalizedModule (Submonoid.powers (φ f))
      (((affineAlgebraModulesToSheaf φ).obj F).obj.map (D f).leTop.op).hom := by
  let U : (Spec R).Opens := D f
  let _ := φ.hom.toAlgebra
  let X := (affineAlgebraModulesToSheaf φ).obj F
  let Y := modulesSpecToSheaf.obj (underlyingAffineModule φ F)
  let M (U : (Spec R).Opens) := X.obj.obj (op U)
  let _ (U : (Spec R).Opens) : Module R (M U) := Module.compHom (M U) φ.hom
  let _ (U : (Spec R).Opens) : IsScalarTower R S (M U) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let e (U : (Spec R).Opens) : (M U : Type u) ≃ₗ[R] (Y.obj.obj (op U) : Type u) :=
    { __ := AddEquiv.refl _
      map_smul' := fun r x => (specModulesToSheaf_affineAlgebra_smul φ F U r x).symm }
  let ρ : M ⊤ →ₗ[S] M U := (X.obj.map U.leTop.op).hom
  let ρ' := (Y.obj.map U.leTop.op).hom
  have hρ : (e U).toLinearMap.comp (ρ.restrictScalars R) = ρ'.comp (e ⊤).toLinearMap :=
    LinearMap.ext (fun _ => rfl)
  have hloc : IsLocalizedModule (.powers f) (ρ.restrictScalars R) := by
    rw [← IsLocalizedModule.comp_iff_of_bijective_left _ _ (e U).bijective, hρ,
      IsLocalizedModule.comp_iff_of_bijective_right _ _ (e ⊤).bijective]
    exact (isIso_fromTildeΓ_iff_isLocalizing _).mp
      ((isQuasicoherent_iff_isIso_fromTildeΓ _).mp hF) f
  change IsLocalizedModule (.powers (algebraMap R S f)) ρ
  rw [← Algebra.algebraMapSubmonoid_powers]
  exact IsLocalizedModule.of_restrictScalars (.powers f) ρ

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebra_sec_smul (F : SheafOfModules.{u} A) (U : (Spec R).Opens)
    (s : S) (m : ((affineAlgebraModulesToSheaf φ).obj F).obj.obj (op U)) :
    let m' : F.val.obj (op U) := m
    s • m = (affineAlgebraSectionMap φ U s) • m' := by
  have h := congrArg (fun a : S ⟶ (AC).obj.obj (op U) => a s)
    (affineAlgebraSectionMap_naturality φ U.leTop)
  change (((A).obj.map U.leTop.op) (affineAlgebraSectionMap φ ⊤ s)) •
    (show F.val.obj (op U) from m) = _
  exact congrArg (fun t : (A).obj.obj (op U) => t • (show F.val.obj (op U) from m)) h

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraModulesToSheaf_map_smul_basic
    {F G : SheafOfModules.{u} A}
    (a : (affineAlgebraModulesToSheaf φ).obj F ⟶ (affineAlgebraModulesToSheaf φ).obj G)
    (f : R) (r : (A).obj.obj (op (D f))) (x : F.val.obj (op (D f))) :
    let ax : G.val.obj (op (D f)) := a.hom.app (op (D f)) x
    a.hom.app (op (D f)) (r • x) = r • ax := by
  let U : (Spec R).Opens := D f
  let T : CommRingCat.{u} := (AC).obj.obj (op U)
  let _ := (affineAlgebraSectionMap φ U).hom.toAlgebra
  have hl : IsLocalization.Away (φ f) T := isLocalization_affine_sections φ f
  let X := F.val.obj (op U)
  let Y := G.val.obj (op U)
  let _ : Module S X := Module.compHom X (affineAlgebraSectionMap φ U).hom
  let _ : Module S Y := Module.compHom Y (affineAlgebraSectionMap φ U).hom
  let _ : IsScalarTower S T X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let _ : IsScalarTower S T Y := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  let b : X →ₗ[S] Y :=
    { toFun := (a.hom.app (op U))
      map_add' := fun x y => (a.hom.app (op U)).hom.map_add x y
      map_smul' := fun s x => by
        change a.hom.app (op U) (affineAlgebraSectionMap φ U s • x) =
          (affineAlgebraSectionMap φ U s) • (show Y from a.hom.app (op U) x)
        have hx := affineAlgebra_sec_smul φ F U s x
        have hy := affineAlgebra_sec_smul φ G U s (a.hom.app (op U) x)
        exact (congrArg (a.hom.app (op U)) hx.symm).trans
          (((a.hom.app (op U)).hom.map_smul s x).trans hy) }
  exact (IsLocalization.linearMap_compatibleSMul (.powers (φ f)) T X Y).map_smul b r x

set_option backward.isDefEq.respectTransparency false in
/-- Maps of modules over an associated algebra are determined by, and can be
checked on, maps of their sheaves of modules over the global algebra. -/
noncomputable def affineAlgebraModulesToSheafFullyFaithful :
    (affineAlgebraModulesToSheaf φ).FullyFaithful where
  preimage {F G} a := by
    let b := Functor.whiskerRight a.hom (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u})
    refine ⟨PresheafOfModules.homMk b (fun U r x => ?_)⟩
    apply TopCat.Presheaf.IsSheaf.section_ext G.isSheaf
    intro p hp
    obtain ⟨W, ⟨_, ⟨f, rfl⟩, rfl⟩, hpf, hf⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hp U.unop.2
    let V : (Spec R).Opens := D f
    let i : V ⟶ U.unop := homOfLE hf
    refine ⟨V, hf, hpf, ?_⟩
    let c (U : (Spec R).Opensᵒᵖ) : F.val.obj U → G.val.obj U := b.app U
    change G.val.map i.op (c U (r • x)) = G.val.map i.op (r • c U x)
    have hb (y : F.val.obj U) :
        G.val.map i.op (c U y) = c (op V) (F.val.map i.op y) :=
      (NatTrans.naturality_apply b i.op y).symm
    rw [hb, G.val.map_smul, hb, F.val.map_smul]
    exact affineAlgebraModulesToSheaf_map_smul_basic φ a f _ _
  map_preimage a := by
    apply CategoryTheory.Sheaf.hom_ext
    apply NatTrans.ext
    funext U
    apply ModuleCat.hom_ext
    exact LinearMap.ext (fun _ => rfl)
  preimage_map a := by ext U x; rfl

section Reconstruction

variable {X Y : TopCat.Sheaf (ModuleCat.{u} S) (Spec R)}

private abbrev AffineAlgebraLocalizing (X : TopCat.Sheaf (ModuleCat.{u} S) (Spec R)) : Prop :=
  ∀ f : R, IsLocalizedModule (.powers (φ f)) (X.obj.map (D f).leTop.op).hom

private abbrev AffineAlgebraInverts (Y : TopCat.Sheaf (ModuleCat.{u} S) (Spec R)) : Prop :=
  ∀ (f : R) (r : Submonoid.powers (φ f)),
    IsUnit (algebraMap S (Module.End S (Y.obj.obj (op (D f)))) r)

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraInverts (F : SheafOfModules.{u} A) :
    AffineAlgebraInverts φ ((affineAlgebraModulesToSheaf φ).obj F) := by
  intro f r
  let U := D f
  let T : CommRingCat.{u} := (AC).obj.obj (op U)
  let X := F.val.obj (op U)
  let : Algebra S T := (affineAlgebraSectionMap φ U).hom.toAlgebra
  let : Module S X := Module.compHom X (affineAlgebraSectionMap φ U).hom
  let : IsScalarTower S T X := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  have hl : IsLocalization.Away (φ f) T := isLocalization_affine_sections φ f
  let Y := ((affineAlgebraModulesToSheaf φ).obj F).obj.obj (op U)
  let e : (Y : Type u) ≃ₗ[S] (X : Type u) :=
    { __ := AddEquiv.refl _
      map_smul' := fun s x => affineAlgebra_sec_smul φ F U s x }
  let k : T →ₐ[S] Module.End S X := Algebra.lsmul S S X
  have h : IsUnit (algebraMap S (Module.End S X) r) := by
    have hu : IsUnit (algebraMap S T r) := IsLocalization.map_units T r
    have hk : IsUnit (k (algebraMap S T r)) := hu.map k.toRingHom
    rw [k.commutes] at hk
    exact hk
  let e' := e.conjRingEquiv
  have he : e' (algebraMap S (Module.End S Y) r) = algebraMap S (Module.End S X) r := by
    apply LinearMap.ext
    intro x
    change e ((r : S) • e.symm x) = (r : S) • x
    rw [e.map_smul, e.apply_symm_apply]
  exact (isUnit_map_iff e' _).mp (he.symm ▸ h)

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraBasicOpen_canDivide (h : AffineAlgebraInverts φ Y)
    (f g : R) (i : D g ⟶ D f) (r : Submonoid.powers (φ f)) :
    IsUnit (algebraMap S (Module.End S (Y.obj.obj (op (D g)))) r) := by
  let T := Module.End S (Y.obj.obj (op (D g)))
  let k := algebraMap S T
  have hg : IsUnit (k (φ g)) := h g ⟨φ g, Submonoid.mem_powers _⟩
  obtain ⟨n, a, ha⟩ : ∃ n, f ∣ g ^ n := by
    simpa only [Ideal.mem_radical_iff, Ideal.mem_span_singleton] using
      (PrimeSpectrum.basicOpen_le_basicOpen_iff g f).mp (leOfHom i)
  have hn : IsUnit (k (φ f) * k (φ a)) := by
    rw [← map_mul, ← map_mul, ← ha, map_pow, map_pow]
    exact hg.pow n
  have hf := ((Commute.isUnit_mul_iff (b := k (φ a)) (.map (.all _ _) _)).mp hn).1
  obtain ⟨m, hm⟩ := r.property
  change IsUnit (k r)
  rw [← hm, map_pow]
  exact hf.pow m

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineModuleBasicOpenMap
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) (f : R) :
    X.obj.obj (op (D f)) ⟶ Y.obj.obj (op (D f)) :=
  @ModuleCat.ofHom _ _ _ _ _ _ _ _ (by
    let p := (X.obj.map (D f).leTop.op).hom
    let q := (Y.obj.map (D f).leTop.op).hom
    have hp := hX f
    exact IsLocalizedModule.lift (.powers (φ f)) p (q.comp a.hom) (hY f))

set_option backward.isDefEq.respectTransparency false in
private theorem affineModuleBasicOpenMap_on_global
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) (f : R) :
    X.obj.map (D f).leTop.op ≫ affineModuleBasicOpenMap φ hX hY a f =
      a ≫ Y.obj.map (D f).leTop.op := by
  apply ModuleCat.hom_ext
  exact IsLocalizedModule.lift_comp (.powers (φ f)) _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem affineModuleBasicOpenMap_naturality
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) (f g : R) (i : D g ⟶ D f) :
    X.obj.map i.op ≫ affineModuleBasicOpenMap φ hX hY a g =
      affineModuleBasicOpenMap φ hX hY a f ≫ Y.obj.map i.op := by
  apply ModuleCat.hom_ext
  let p := (X.obj.map (D f).leTop.op).hom
  have hp := hX f
  apply IsLocalizedModule.ext (.powers (φ f)) p (affineAlgebraBasicOpen_canDivide φ hY f g i)
  change (X.obj.map (D f).leTop.op ≫ X.obj.map i.op ≫ affineModuleBasicOpenMap φ hX hY a g).hom =
    (X.obj.map (D f).leTop.op ≫ affineModuleBasicOpenMap φ hX hY a f ≫ Y.obj.map i.op).hom
  let U : (Spec R).Opens := D f
  let V : (Spec R).Opens := D g
  let kf : op (⊤ : (Spec R).Opens) ⟶ op U := U.leTop.op
  let kg : op (⊤ : (Spec R).Opens) ⟶ op V := V.leTop.op
  have hi : kf ≫ i.op = kg := Subsingleton.elim _ _
  change (X.obj.map kf ≫ X.obj.map i.op ≫ affineModuleBasicOpenMap φ hX hY a g).hom =
    (X.obj.map kf ≫ affineModuleBasicOpenMap φ hX hY a f ≫ Y.obj.map i.op).hom
  rw [← Category.assoc (X.obj.map kf), ← X.obj.map_comp, hi]
  have e₁ := affineModuleBasicOpenMap_on_global φ hX hY a g
  have e₂ := affineModuleBasicOpenMap_on_global φ hX hY a f
  change X.obj.map kg ≫ affineModuleBasicOpenMap φ hX hY a g = a ≫ Y.obj.map kg at e₁
  change X.obj.map kf ≫ affineModuleBasicOpenMap φ hX hY a f = a ≫ Y.obj.map kf at e₂
  rw [e₁, ← Category.assoc (X.obj.map kf), e₂, Category.assoc, ← Y.obj.map_comp, hi]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineModuleComparisonOnBasis
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) :
    (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙ X.obj ⟶
      (inducedFunctor (@PrimeSpectrum.basicOpen R _)).op ⋙ Y.obj where
  app f := affineModuleBasicOpenMap φ hX hY a f.unop
  naturality {f g} i := affineModuleBasicOpenMap_naturality φ hX hY a f.unop g.unop i.unop.hom

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineModuleComparison
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) : X ⟶ Y :=
  ⟨TopCat.Sheaf.restrictHomEquivHom X.obj Y PrimeSpectrum.isBasis_basic_opens
    (affineModuleComparisonOnBasis φ hX hY a)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affineModuleComparison_on_top
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraInverts φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) :
    (affineModuleComparison φ hX hY a).hom.app (op ⊤) = a := by
  have h := affineModuleBasicOpenMap_on_global φ hX hY a 1
  have h' : (affineModuleComparison φ hX hY a).hom.app (op (D (1 : R))) =
      affineModuleBasicOpenMap φ hX hY a 1 :=
    TopCat.Sheaf.extend_hom_app _ _ PrimeSpectrum.isBasis_basic_opens
      (affineModuleComparisonOnBasis φ hX hY a) 1
  rw [← h'] at h
  rw [PrimeSpectrum.basicOpen_one] at h
  change X.obj.map (𝟙 (op (⊤ : (Spec R).Opens))) ≫
      (affineModuleComparison φ hX hY a).hom.app (op ⊤) =
    a ≫ Y.obj.map (𝟙 (op (⊤ : (Spec R).Opens))) at h
  have hx := X.obj.map_id (op (⊤ : (Spec R).Opens))
  have hy := Y.obj.map_id (op (⊤ : (Spec R).Opens))
  rw [hx, hy, Category.id_comp, Category.comp_id] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_affineModuleComparison
    (hX : AffineAlgebraLocalizing φ X) (hY : AffineAlgebraLocalizing φ Y)
    (a : X.obj.obj (op ⊤) ⟶ Y.obj.obj (op ⊤)) [IsIso a] :
    IsIso (affineModuleComparison φ hX (fun f => (hY f).map_units) a) := by
  apply TopCat.Sheaf.isIso_iff_isIso_basis PrimeSpectrum.isBasis_basic_opens
  intro f
  change IsIso ((TopCat.Sheaf.restrictHomEquivHom X.obj Y PrimeSpectrum.isBasis_basic_opens
    (affineModuleComparisonOnBasis φ hX (fun f => (hY f).map_units) a)).app (op (D f)))
  rw [TopCat.Sheaf.extend_hom_app]
  change IsIso (affineModuleBasicOpenMap φ hX (fun f => (hY f).map_units) a f)
  refine ModuleCat.isIso_of_isLocalizedModule_comp (hX f) ?_
  rw [affineModuleBasicOpenMap_on_global]
  exact (IsLocalizedModule.comp_iff_of_bijective_right _ _
    (ConcreteCategory.bijective_of_isIso a)).mpr (hY f)

set_option backward.isDefEq.respectTransparency false in
noncomputable def affineModuleGlobalSectionsIso (M : ModuleCat S) :
    (((affineAlgebraModulesToSheaf φ).obj ((affineAlgebraModuleFunctor φ).obj M)).obj.obj (op ⊤)) ≅ M := by
  exact (tilde.isoTop M).symm

set_option backward.isDefEq.respectTransparency false in
/-- A module over an associated affine algebra whose underlying structure module
is quasi-coherent is associated to its module of global sections. -/
noncomputable def affineAlgebraModuleFromGlobalSectionsIso
    (F : SheafOfModules.{u} A) (hF : (underlyingAffineModule φ F).IsQuasicoherent) :
    (affineAlgebraModuleFunctor φ).obj
      (((affineAlgebraModulesToSheaf φ).obj F).obj.obj (op ⊤)) ≅ F := by
  let M := ((affineAlgebraModulesToSheaf φ).obj F).obj.obj (op ⊤)
  let F' := (affineAlgebraModuleFunctor φ).obj M
  have hF' : (underlyingAffineModule φ F').IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      ((affineAlgebraModuleRestrictScalarsIso φ).app M).symm
      (inferInstance : (tilde ((ModuleCat.restrictScalars φ.hom).obj M)).IsQuasicoherent)
  let e := affineModuleGlobalSectionsIso φ M
  let a := affineModuleComparison φ (isLocalizing_affineAlgebraModule φ F' hF')
    (affineAlgebraInverts φ F) e.hom
  have ha : IsIso a := isIso_affineModuleComparison φ
    (isLocalizing_affineAlgebraModule φ F' hF') (isLocalizing_affineAlgebraModule φ F hF) e.hom
  exact (affineAlgebraModulesToSheafFullyFaithful φ).preimageIso (asIso a)

end Reconstruction

end GlobalSections

section LocalPresentations

open AlgebraicGeometry TopologicalSpace Opposite
open Scheme.Modules SheafOfModules

variable {X : Scheme.{u}} {S : TopCat.Sheaf RingCat.{u} X} (α : X.ringCatSheaf ⟶ S)

set_option backward.isDefEq.respectTransparency false in
private theorem isQuasicoherent_restrictAlgebraModule_overAffine
    (hS : ((restrictScalars α).obj (unit S)).IsQuasicoherent)
    (F : SheafOfModules.{u} S) (U : X.Opens) (hU : IsAffineOpen U)
    (P : (F.over U).Presentation) :
    (restrict ((restrictScalars α).obj F) U.ι).IsQuasicoherent := by
  let K := (Opens.grothendieckTopology X).over U
  let α' := ((Over.forget U).sheafPushforwardContinuous RingCat.{u} K _).map α
  let Q := restrictScalars.{u} α'
  let E := (overEquiv U).functor
  let R := Γ(X, U)
  let j := hU.isoSpec.inv
  let H := restrictFunctor j
  let T := Q ⋙ E ⋙ H
  have hQ : PreservesColimitsOfSize.{u, u} Q := restrictScalars_preservesColimitsOfSize α'
  have hE : PreservesColimitsOfSize.{u, u} E :=
    (overEquiv U).toAdjunction.leftAdjoint_preservesColimits
  have hH : PreservesColimitsOfSize.{u, u} H := inferInstance
  have hEa : E.Additive := ⟨by intros; rfl⟩
  have hHa : H.Additive := ⟨by intros; rfl⟩
  have hTa : T.Additive := inferInstanceAs (Q ⋙ E ⋙ H).Additive
  let q (F : SheafOfModules.{u} S) :
      Q.obj (F.over U) ≅ ((restrictScalars α).obj F).over U :=
    Iso.refl _
  let e (F : SheafOfModules.{u} S) :
      T.obj (F.over U) ≅ H.obj (restrict ((restrictScalars α).obj F) U.ι) :=
    H.mapIso (E.mapIso (q F) ≪≫ (overFunctorEquiv U).app _)
  have hT : (T.obj (unit (S.over U))).IsQuasicoherent :=
    (isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (e (unit S)).symm inferInstance
  have h := isQuasicoherent_of_map_presentation T hT P
  have h' : (H.obj (restrict ((restrictScalars α).obj F) U.ι)).IsQuasicoherent :=
    (isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso (e F) h
  let b := (restrictFunctorComp hU.isoSpec.hom j).symm ≪≫
    restrictFunctorCongr hU.isoSpec.hom_inv_id ≪≫ restrictFunctorId
  have h'' : ((restrictFunctor hU.isoSpec.hom).obj
      (H.obj (restrict ((restrictScalars α).obj F) U.ι))).IsQuasicoherent :=
    isQuasicoherent_restrictFunctor hU.isoSpec.hom _
  exact (isQuasicoherent U.toScheme.ringCatSheaf).prop_of_iso (b.app _) h''

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent module over a quasi-coherent algebra is quasi-coherent after
restricting scalars to the structure sheaf. -/
theorem isQuasicoherent_restrictAlgebraModule
    (hS : ((restrictScalars α).obj (unit S)).IsQuasicoherent)
    (F : SheafOfModules.{u} S) [F.IsQuasicoherent] :
    ((restrictScalars α).obj F).IsQuasicoherent := by
  classical
  obtain ⟨σ⟩ := IsQuasicoherent.nonempty_quasicoherentData (M := F)
  choose κ hsub heq using fun i ↦ Opens.isBasis_iff_cover.mp X.isBasis_affineOpens (σ.X i)
  let I := Σ i : σ.I, κ i
  let U (i : I) : X.Opens := i.2
  have hU : IsOpenCover U := by
    have hσ := (Opens.coversTop_iff X σ.X).mp σ.coversTop
    rw [IsOpenCover, iSup_sigma, ← hσ]
    refine iSup_congr fun i => ?_
    rw [heq i, sSup_eq_iSup']
  have hAff (i : I) : IsAffineOpen (U i) := hsub _ i.2.2
  let p (i : I) : (F.over (U i)).Presentation := by
    let k : U i ⟶ σ.X i.1 := homOfLE (by
      rw [heq]
      exact le_sSup i.2.property)
    exact (σ.presentation i.1).map (overMap S k) (overMapUnitIso k).symm
  have hq (i : I) : (restrict ((restrictScalars α).obj F) (U i).ι).IsQuasicoherent :=
    isQuasicoherent_restrictAlgebraModule_overAffine α hS F (U i) (hAff i) (p i)
  let pres (i : I) : (restrict ((restrictScalars α).obj F) (U i).ι).Presentation := by
    let j := (hAff i).isoSpec.inv
    let M := (restrict ((restrictScalars α).obj F) (U i).ι).restrict j
    have hM : M.IsQuasicoherent := inferInstance
    let G := moduleSpecΓFunctor.obj M
    let e : tilde G ≅ M := asIso M.fromTildeΓ
    let N := LinearMap.ker (Finsupp.linearCombination Γ(X, U i) (fun k : (Set.univ : Set G) => k.val))
    let p := presentationTilde G .univ (by simp) N (Submodule.span_eq N)
    let b := (restrictFunctorComp (hAff i).isoSpec.hom j).symm ≪≫
      restrictFunctorCongr (hAff i).isoSpec.hom_inv_id ≪≫ restrictFunctorId
    exact (presentationRestrict (hAff i).isoSpec.hom (p.ofIsIso e.hom)).ofIsIso (b.app _).hom
  exact CoherentModules.isQuasicoherent_of_openCover_presentation U hU pres

section GlobalReconstruction

variable {R : CommRingCat.{u}} (B : TopCat.Sheaf CommRingCat.{u} (Spec R))
  (σ : (Spec R).sheaf ⟶ B)

/-- The reconstruction map after forgetting commutativity of the sheaves of rings. -/
noncomputable abbrev reconstructionRingMap :
    affineAlgebraSheaf (globalAlgebraMap B σ) ⟶ underlyingRingSheaf B :=
  (sheafCompose _ (forget₂ CommRingCat.{u} RingCat.{u})).map (affineAlgebraFromGlobalSections B σ)

set_option backward.isDefEq.respectTransparency false in
private theorem reconstructionRingMap_comp :
    affineAlgebraSheafHom (globalAlgebraMap B σ) ≫ reconstructionRingMap B σ =
      toUnderlyingRingSheaf B σ := by
  let C := sheafCompose (Opens.grothendieckTopology (Spec R)) (forget₂ CommRingCat.{u} RingCat.{u})
  change C.map (affineCommAlgebraSheafHom (globalAlgebraMap B σ)) ≫
    C.map (affineAlgebraFromGlobalSections B σ) = C.map σ
  rw [← C.map_comp, affineAlgebraFromGlobalSections_comm]

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.4.3, a quasi-coherent module over a quasi-coherent affine algebra
is associated to a module over the algebra of global sections. The comparison
uses the canonical reconstruction isomorphism of the algebra sheaf. -/
theorem exists_associated_affineAlgebraModule
    (hB : (underlyingStructureModule B σ).IsQuasicoherent)
    (F : SheafOfModules.{u} (underlyingRingSheaf B)) [F.IsQuasicoherent] :
    ∃ M : ModuleCat (B.obj.obj (op ⊤)),
      Nonempty ((affineAlgebraModuleFunctor (globalAlgebraMap B σ)).obj M ≅
        (restrictScalars (reconstructionRingMap B σ)).obj F) := by
  let H := (restrictScalars (reconstructionRingMap B σ)).obj F
  let k := globalAlgebraMap B σ
  have hF := isQuasicoherent_restrictAlgebraModule (toUnderlyingRingSheaf B σ) hB F
  have hH : (underlyingAffineModule k H).IsQuasicoherent := by
    let e : (restrictScalars (toUnderlyingRingSheaf B σ)).obj F ≅
        underlyingAffineModule k H := by
      rw [← reconstructionRingMap_comp B σ]
      exact Iso.refl _
    exact (isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso e hF
  exact ⟨_, ⟨affineAlgebraModuleFromGlobalSectionsIso k H hH⟩⟩

end GlobalReconstruction

end LocalPresentations

section FullFaithfulness

open AlgebraicGeometry TopologicalSpace Opposite

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)
local notation "A" => affineAlgebraSheaf φ
local notation "D" => PrimeSpectrum.basicOpen

set_option backward.isDefEq.respectTransparency false in
private theorem affineModuleShadow_hom_ext {X Y : TopCat.Sheaf (ModuleCat.{u} S) (Spec R)}
    (hX : ∀ f : R, IsLocalizedModule (Submonoid.powers (φ f)) (X.obj.map (D f).leTop.op).hom)
    (hY : AffineAlgebraInverts φ Y)
    {a b : X ⟶ Y} (h : a.hom.app (op ⊤) = b.hom.app (op ⊤)) : a = b := by
  apply CategoryTheory.Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  apply ModuleCat.hom_ext
  have hx := hX f
  apply IsLocalizedModule.ext (.powers (φ f)) (X.obj.map (D f).leTop.op).hom (hY f)
  change (X.obj.map (D f).leTop.op ≫ a.hom.app (op (D f))).hom =
    (X.obj.map (D f).leTop.op ≫ b.hom.app (op (D f))).hom
  rw [a.hom.naturality, b.hom.naturality, h]

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebra_underlying_isQuasicoherent (M : ModuleCat S) :
    (underlyingAffineModule φ ((affineAlgebraModuleFunctor φ).obj M)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    ((affineAlgebraModuleRestrictScalarsIso φ).app M).symm
    (inferInstance : (tilde ((ModuleCat.restrictScalars φ.hom).obj M)).IsQuasicoherent)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism between associated algebra modules is the associated map of a
unique morphism between the modules of global sections. -/
noncomputable def affineAlgebraModuleFunctorFullyFaithful :
    (affineAlgebraModuleFunctor φ).FullyFaithful where
  preimage {M N} a :=
    (affineModuleGlobalSectionsIso φ M).inv ≫
      ((affineAlgebraModulesToSheaf φ).map a).hom.app (op ⊤) ≫
    (affineModuleGlobalSectionsIso φ N).hom
  map_preimage {M N} a := by
    let F := affineAlgebraModuleFunctor φ
    let G := affineAlgebraModulesToSheaf φ
    let eM := affineModuleGlobalSectionsIso φ M
    let eN := affineModuleGlobalSectionsIso φ N
    let b := eM.inv ≫ (G.map a).hom.app (op ⊤) ≫ eN.hom
    apply (affineAlgebraModulesToSheafFullyFaithful φ).map_injective
    change (F ⋙ G).map b = G.map a
    apply affineModuleShadow_hom_ext φ
      (isLocalizing_affineAlgebraModule φ (F.obj M) (affineAlgebra_underlying_isQuasicoherent φ M))
      (affineAlgebraInverts φ (F.obj N))
    have hn : ((F ⋙ G).map b).hom.app (op ⊤) ≫ eN.hom = eM.hom ≫ b :=
      (tilde.toTildeΓNatIso (R := S)).inv.naturality b
    rw [← cancel_mono eN.hom, hn]
    simp [b, eM]
  preimage_map {M N} a := by
    let F := affineAlgebraModuleFunctor φ
    let G := affineAlgebraModulesToSheaf φ
    let eM := affineModuleGlobalSectionsIso φ M
    let eN := affineModuleGlobalSectionsIso φ N
    change eM.inv ≫ ((F ⋙ G).map a).hom.app (op ⊤) ≫ eN.hom = a
    rw [show ((F ⋙ G).map a).hom.app (op ⊤) ≫ eN.hom = eM.hom ≫ a from
      (tilde.toTildeΓNatIso (R := S)).inv.naturality a]
    simp [eM]

end FullFaithfulness

section GlobalSectionsNaturality

open AlgebraicGeometry Opposite

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

set_option backward.isDefEq.respectTransparency false in
theorem affineGlobalSectionsIso_natural {M N : ModuleCat S} (a : M ⟶ N) :
    ((affineAlgebraModuleFunctor φ ⋙ affineAlgebraModulesToSheaf φ).map a).hom.app (op ⊤) ≫
      (affineModuleGlobalSectionsIso φ N).hom =
        (affineModuleGlobalSectionsIso φ M).hom ≫ a :=
  (tilde.toTildeΓNatIso (R := S)).inv.naturality a

/-- The global sections of an associated-algebra module, with scalars in the affine algebra. -/
noncomputable abbrev affineAlgebraModuleΓ :
    SheafOfModules.{u} (affineAlgebraSheaf φ) ⥤ ModuleCat.{u} S :=
  affineAlgebraModulesToSheaf φ ⋙ TopCat.Sheaf.forget _ _ ⋙
    (evaluation _ _).obj (op ⊤)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineAlgebraModuleHomEquiv
    (M : ModuleCat.{u} S) (Y : SheafOfModules.{u} (affineAlgebraSheaf φ)) :
    ((affineAlgebraModuleFunctor φ).obj M ⟶ Y) ≃
      (M ⟶ (affineAlgebraModuleΓ φ).obj Y) where
  toFun f := (affineModuleGlobalSectionsIso φ M).inv ≫ (affineAlgebraModuleΓ φ).map f
  invFun g :=
    (affineAlgebraModulesToSheafFullyFaithful φ).preimage
      (affineModuleComparison φ
        (isLocalizing_affineAlgebraModule φ _ (affineAlgebra_underlying_isQuasicoherent φ M))
        (affineAlgebraInverts φ Y) ((affineModuleGlobalSectionsIso φ M).hom ≫ g))
  left_inv f := by
    let F := affineAlgebraModuleFunctor φ
    let G := affineAlgebraModulesToSheaf φ
    let e := affineModuleGlobalSectionsIso φ M
    let hX := isLocalizing_affineAlgebraModule φ (F.obj M) (affineAlgebra_underlying_isQuasicoherent φ M)
    let hY := affineAlgebraInverts φ Y
    let g := e.hom ≫ e.inv ≫ (affineAlgebraModuleΓ φ).map f
    let b := affineModuleComparison φ hX hY g
    let full := affineAlgebraModulesToSheafFullyFaithful φ
    change full.preimage b = f
    apply full.map_injective
    rw [full.map_preimage]
    apply affineModuleShadow_hom_ext φ hX hY
    rw [affineModuleComparison_on_top]
    change e.hom ≫ e.inv ≫ (G.map f).hom.app (op ⊤) = _
    rw [Iso.hom_inv_id_assoc]
  right_inv g := by
    let F := affineAlgebraModuleFunctor φ
    let G := affineAlgebraModulesToSheaf φ
    let e := affineModuleGlobalSectionsIso φ M
    let hX := isLocalizing_affineAlgebraModule φ (F.obj M) (affineAlgebra_underlying_isQuasicoherent φ M)
    let hY := affineAlgebraInverts φ Y
    let b := affineModuleComparison φ hX hY (e.hom ≫ g)
    let full := affineAlgebraModulesToSheafFullyFaithful φ
    change e.inv ≫ (G.map (full.preimage b)).hom.app (op ⊤) = g
    rw [full.map_preimage, affineModuleComparison_on_top, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The associated algebra module functor is left adjoint to global sections. -/
noncomputable def affineAlgebraModuleAdjunction :
    affineAlgebraModuleFunctor φ ⊣ affineAlgebraModuleΓ φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := affineAlgebraModuleHomEquiv φ
      homEquiv_naturality_left_symm := fun {X' X Y} f g => by
        let E := affineAlgebraModuleHomEquiv φ
        let q := (E X Y).symm g
        apply (E X' Y).injective
        rw [Equiv.apply_symm_apply]
        change f ≫ g = (affineModuleGlobalSectionsIso φ X').inv ≫
          (affineAlgebraModuleΓ φ).map ((affineAlgebraModuleFunctor φ).map f ≫ q)
        have h := affineGlobalSectionsIso_natural φ f
        have hg : (affineModuleGlobalSectionsIso φ X).inv ≫ (affineAlgebraModuleΓ φ).map q = g :=
          (E X Y).apply_symm_apply g
        let e := affineModuleGlobalSectionsIso φ X
        let e' := affineModuleGlobalSectionsIso φ X'
        have he : f ≫ e.inv = e'.inv ≫
            (affineAlgebraModuleΓ φ).map ((affineAlgebraModuleFunctor φ).map f) := by
          apply (cancel_mono e.hom).mp
          change (f ≫ e.inv) ≫ e.hom = (e'.inv ≫
            ((affineAlgebraModuleFunctor φ ⋙ affineAlgebraModulesToSheaf φ).map f).hom.app (op ⊤)) ≫ e.hom
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, h,
            Iso.inv_hom_id_assoc]
        rw [Functor.map_comp, ← hg, ← Category.assoc f, he, Category.assoc]
      homEquiv_naturality_right := fun {X Y Y'} f g => by
        change (affineModuleGlobalSectionsIso φ X).inv ≫
          (affineAlgebraModuleΓ φ).map (f ≫ g) =
          ((affineModuleGlobalSectionsIso φ X).inv ≫ (affineAlgebraModuleΓ φ).map f) ≫
            (affineAlgebraModuleΓ φ).map g
        rw [Functor.map_comp, Category.assoc] }

end GlobalSectionsNaturality

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
