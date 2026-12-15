module

public import ProjectSinthome.EGAI.OpenGluing
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Tactic.TFAE

/-! Extension across quasi-compact opens of affine spectra in EGA I.1.4. -/

public section

open ProjectSinthome.EGAI.OpenGluing
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite PrimeSpectrum
open Scheme.Modules
open scoped AlgebraicGeometry

universe u

namespace ProjectSinthome.EGAI.QuasicoherentOpen

section Composite

variable {R X Y Z : Type*} [CommRing R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    [AddCommGroup Z] [Module R Z]

/-- If the first map localizes at g and the composite at g*r, the second map
localizes at r, provided g and r act invertibly on the composite's target. -/
private theorem isLocalizedModule_away_of_comp_mul (g r : R) (i : X →ₗ[R] Y) (j : Y →ₗ[R] Z)
    (hi : IsLocalizedModule.Away g i)
    (hji : IsLocalizedModule.Away (g * r) (j.comp i))
    (hgu : IsUnit (algebraMap R (Module.End R Z) g))
    (hru : IsUnit (algebraMap R (Module.End R Z) r)) :
    IsLocalizedModule.Away r j := by
  have hgy (n : ℕ) : Function.Bijective ((g ^ n) • · : Y → Y) := by
    have h := hi.map_units ⟨g ^ n, ⟨n, rfl⟩⟩
    exact (Module.End.isUnit_iff _).mp h
  have hgz (n : ℕ) : Function.Injective ((g ^ n) • · : Z → Z) := by
    have h : IsUnit (algebraMap R (Module.End R Z) (g ^ n)) := by
      rw [map_pow]
      exact hgu.pow n
    exact ((Module.End.isUnit_iff _).mp h).1
  apply IsLocalizedModule.Away.mk_of_addCommGroup hru
  · intro z
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers (g * r)) (j.comp i) z
    obtain ⟨y, hy⟩ := (hgy n).2 (i x)
    refine ⟨n, y, (hgz n) ?_⟩
    change g ^ n • (r ^ n • z) = g ^ n • j y
    simpa only [Submonoid.smul_def, mul_pow, mul_smul, LinearMap.comp_apply, ← j.map_smul,
      hy] using hx
  · intro y hy
    obtain ⟨⟨x, ⟨_, n, rfl⟩⟩, hx⟩ := IsLocalizedModule.surj (Submonoid.powers g) i y
    change g ^ n • y = i x at hx
    have hzero : j.comp i x = 0 := by
      rw [LinearMap.comp_apply, ← hx, j.map_smul, hy, smul_zero]
    obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalizedModule.eq_zero_iff
      (Submonoid.powers (g * r)) (j.comp i)).mp hzero
    have h := congrArg i hk
    change i ((g * r)^k • x) = i 0 at h
    rw [i.map_smul, map_zero, ← hx, mul_pow, mul_smul, smul_comm (r ^ k) (g ^ n),
      ← mul_smul, ← pow_add] at h
    refine ⟨k, (hgy (k + n)).1 ?_⟩
    simpa using h

end Composite

variable {R : CommRingCat.{u}}

/-- The canonical map from the spectrum of the principal localization to an
open subset containing its basic open. -/
noncomputable def basicOpenToOpen (V : (Spec R).Opens) (g : R) (hg : basicOpen g ≤ V) :
    Spec (CommRingCat.of (Localization.Away g)) ⟶ V.toScheme :=
  (basicOpenIsoSpecAway g).inv ≫ (Spec R).homOfLE hg

set_option backward.isDefEq.respectTransparency false in
instance (V : (Spec R).Opens) (g : R) (hg : basicOpen g ≤ V) :
    IsOpenImmersion (basicOpenToOpen V g hg) := by
  unfold basicOpenToOpen
  infer_instance

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
theorem basicOpenToOpen_comp_ι (V : (Spec R).Opens) (g : R) (hg : basicOpen g ≤ V) :
    basicOpenToOpen V g hg ≫ V.ι =
      Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))) := by
  simp [basicOpenToOpen, basicOpenIsoSpecAway]

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the direct image along an ambient basic open in its original
domain gives the original restriction. -/
noncomputable def restrictPushforwardBasicOpenIso
    (V : (Spec R).Opens) (F : V.toScheme.Modules) (g : R) (hg : basicOpen g ≤ V) :
    (((Scheme.Modules.pushforward V.ι).obj F).restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))) ≅
      F.restrict (basicOpenToOpen V g hg) := by
  let k := basicOpenToOpen V g hg
  exact (Scheme.Modules.restrictFunctorCongr (basicOpenToOpen_comp_ι V g hg).symm).app
    ((Scheme.Modules.pushforward V.ι).obj F) ≪≫
    (Scheme.Modules.restrictFunctorComp k V.ι).app ((Scheme.Modules.pushforward V.ι).obj F) ≪≫
    (Scheme.Modules.restrictFunctor k).mapIso ((Scheme.Modules.restrictFunctorAdjCounitIso V.ι).app F)

set_option backward.isDefEq.respectTransparency false in
private theorem isQuasicoherent_restrict_pushforward_away
    (V : (Spec R).Opens) (F : V.toScheme.Modules) [F.IsQuasicoherent] (g : R)
    (hg : basicOpen g ≤ V) :
    (((Scheme.Modules.pushforward V.ι).obj F).restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))).IsQuasicoherent := by
  have hQ : (F.restrict (basicOpenToOpen V g hg)).IsQuasicoherent := inferInstance
  exact ObjectProperty.prop_of_iso
    (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of (Localization.Away g))).ringCatSheaf)
    (restrictPushforwardBasicOpenIso V F g hg).symm hQ

set_option backward.isDefEq.respectTransparency false in
private theorem isQuasicoherent_restrict_basicOpen_le
    (M : (Spec R).Modules) (g f : R) (h : basicOpen f ≤ basicOpen g)
    (hQ : (M.restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))).IsQuasicoherent) :
    (M.restrict (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))).IsQuasicoherent := by
  let k := basicOpenToOpen (basicOpen g) f h ≫ (basicOpenIsoSpecAway g).hom
  let jf := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))
  let jg := Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g)))
  have hk : k ≫ jg = jf := by
    dsimp only [k, jf, jg]
    rw [Category.assoc, basicOpenIsoSpecAway_hom_SpecMap, basicOpenToOpen_comp_ι]
  let e := (Scheme.Modules.restrictFunctorCongr hk.symm).app M ≪≫
    (Scheme.Modules.restrictFunctorComp k jg).app M
  have : (M.restrict jg).IsQuasicoherent := hQ
  have hQ' : ((M.restrict jg).restrict k).IsQuasicoherent := inferInstance
  exact ObjectProperty.prop_of_iso
    (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of (Localization.Away f))).ringCatSheaf)
    e.symm hQ'

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_pushforward_restriction_of_preimage_eq
    (V : (Spec R).Opens) (F : V.toScheme.Modules) {U W : (Spec R).Opens}
    (h : U ≤ W) (heq : V.ι ⁻¹ᵁ U = V.ι ⁻¹ᵁ W) :
    IsIso ((modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)).obj.map
      (homOfLE h).op) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have he : (Opens.map V.ι.base).map (homOfLE h) = eqToHom heq := Subsingleton.elim _ _
  have : IsIso (((Scheme.Modules.pushforward V.ι).obj F).presheaf.map (homOfLE h).op) := by
    rw [Scheme.Modules.pushforward_obj_presheaf_map, he]
    infer_instance
  exact (ConcreteCategory.isIso_iff_bijective
    (((Scheme.Modules.pushforward V.ι).obj F).presheaf.map (homOfLE h).op)).mp this

private theorem isLocalizedModule_restriction_congr
    (P : TopCat.Sheaf (ModuleCat R) (Spec R)) {U U' V V' : (Spec R).Opens}
    (r : R) (hU : U = U') (hV : V = V') (h : U ≤ V) (h' : U' ≤ V') :
    IsLocalizedModule.Away r (P.obj.map (homOfLE h).op).hom ↔
      IsLocalizedModule.Away r (P.obj.map (homOfLE h').op).hom := by
  subst U'
  subst V'
  rfl

set_option maxHeartbeats 400000 in
private theorem isLocalizing_pushforward_of_basicCover
    (V : (Spec R).Opens) (F : V.toScheme.Modules)
    {ι : Type u} [Finite ι] (g : ι → R) (hg : V = ⨆ i, basicOpen (g i))
    (hlocal : ∀ (i : ι) (g' r : R) (_ : basicOpen g' ≤ basicOpen (g i)),
      IsLocalizedModule.Away r
        ((modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)).obj.map
          (homOfLE (inf_le_left : basicOpen g' ⊓ basicOpen r ≤ basicOpen g')).op).hom) :
    IsLocalizing (modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)) := by
  let M := (Scheme.Modules.pushforward V.ι).obj F
  let P := modulesSpecToSheaf.obj M
  have hgu (i : ι) : basicOpen (g i) ≤ V := (le_iSup (fun i => basicOpen (g i)) i).trans hg.ge
  intro r
  let W := V ⊓ basicOpen r
  have hW : W ≤ V := inf_le_left
  have hinter (g : R) (h : basicOpen g ≤ V) :
      basicOpen g ⊓ W = basicOpen g ⊓ basicOpen r := by
    change basicOpen g ⊓ (V ⊓ basicOpen r) = _
    exact (inf_assoc (α := (Spec R).Opens) (basicOpen g) V (basicOpen r)).symm.trans
      (congrArg (· ⊓ (basicOpen r : (Spec R).Opens)) (inf_eq_left.mpr h))
  have hlocal' (i : ι) (g' : R) (h : basicOpen g' ≤ basicOpen (g i)) :
      IsLocalizedModule.Away r
        (P.obj.map (homOfLE (inf_le_left : basicOpen g' ⊓ W ≤ basicOpen g')).op).hom :=
    (isLocalizedModule_restriction_congr P r (hinter g' (h.trans (hgu i))) rfl _ _).mpr
      (hlocal i g' r h)
  have h₂ (i j : ι) : IsLocalizedModule.Away r
      (P.obj.map (homOfLE (inf_le_left :
        (basicOpen (g i) ⊓ basicOpen (g j)) ⊓ W ≤ basicOpen (g i) ⊓ basicOpen (g j))).op).hom := by
    have eij := (basicOpen_mul (g i) (g j)).symm
    exact (isLocalizedModule_restriction_congr P r (congrArg (· ⊓ W) eij) eij _ _).mpr
      (hlocal' i (g i * g j) (basicOpen_mul_le_left _ _))
  have hloc : IsLocalizedModule.Away r (P.obj.map (homOfLE hW).op).hom :=
    isLocalizedModule_of_finiteOpenCover P V W hW (fun i => basicOpen (g i)) hgu hg.le r
      (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) r
        (show W ≤ basicOpen r from inf_le_right)) (fun i => hlocal' i (g i) le_rfl) h₂
  have hV' : V.ι ⁻¹ᵁ V = V.ι ⁻¹ᵁ (⊤ : (Spec R).Opens) := by simp
  have hW' : V.ι ⁻¹ᵁ W = V.ι ⁻¹ᵁ basicOpen r := by
    apply Opens.ext
    ext x
    change (x.val ∈ V ∧ x.val ∈ basicOpen r) ↔ x.val ∈ basicOpen r
    exact and_iff_right x.property
  let α := P.obj.map V.leTop.op
  let β := P.obj.map (homOfLE (show W ≤ basicOpen r from inf_le_right)).op
  let γ := P.obj.map (basicOpen r).leTop.op
  let δ := P.obj.map (homOfLE hW).op
  have hα : IsIso α := isIso_pushforward_restriction_of_preimage_eq V F (le_top : V ≤ ⊤) hV'
  have hβ : IsIso β := isIso_pushforward_restriction_of_preimage_eq V F _ hW'
  have hSquare : γ ≫ β = α ≫ δ := by
    dsimp only [γ, β, α, δ]
    rw [← P.obj.map_comp, ← P.obj.map_comp]
    exact congrArg (fun k => P.obj.map k) (Subsingleton.elim _ _)
  change IsLocalizedModule (.powers r) γ.hom
  rw [← IsLocalizedModule.comp_iff_of_bijective_left _ β.hom
    (ConcreteCategory.bijective_of_isIso β), ← ModuleCat.hom_comp, hSquare,
    ModuleCat.hom_comp, IsLocalizedModule.comp_iff_of_bijective_right _ α.hom
      (ConcreteCategory.bijective_of_isIso α)]
  exact hloc


/-- On a quasi-compact open of an affine spectrum, localization of the restriction
maps to contained basic opens implies quasi-coherence of the direct image. -/
theorem isQuasicoherent_pushforward_of_principal_restrictions
    (V : (Spec R).Opens) (hV : IsCompact (V : Set (Spec R))) (F : V.toScheme.Modules)
    (h : ∀ (f : R) (hf : basicOpen f ≤ V),
      IsLocalizedModule.Away f
        ((modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)).obj.map
          (homOfLE hf).op).hom) :
    ((Scheme.Modules.pushforward V.ι).obj F).IsQuasicoherent := by
  let M := (Scheme.Modules.pushforward V.ι).obj F
  let P := modulesSpecToSheaf.obj M
  apply (isQuasicoherent_iff_isIso_fromTildeΓ M).mpr
  apply (isIso_fromTildeΓ_iff_isLocalizing M).mpr
  obtain ⟨ι, hι, g, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact V hV
  apply isLocalizing_pushforward_of_basicCover V F g hg
  intro i g' r hgi
  have hg' : basicOpen g' ≤ V :=
    hgi.trans ((le_iSup (fun i => basicOpen (g i)) i).trans hg.ge)
  let U : (Spec R).Opens := basicOpen g'
  let W : (Spec R).Opens := U ⊓ basicOpen r
  have h₁ : W ≤ U := inf_le_left
  have h₂ : W ≤ V := h₁.trans hg'
  have e : W = basicOpen (g' * r) := (basicOpen_mul g' r).symm
  have hmul : IsLocalizedModule.Away (g' * r) (P.obj.map (homOfLE h₂).op).hom :=
    (isLocalizedModule_restriction_congr P (g' * r) e rfl _ _).mpr (h (g' * r) (e ▸ h₂))
  let i := P.obj.map (homOfLE hg').op
  let j := P.obj.map (homOfLE h₁).op
  have hi : IsLocalizedModule.Away g' i.hom := h g' hg'
  have hcomp : j.hom.comp i.hom = (P.obj.map (homOfLE h₂).op).hom := by
    change (i ≫ j).hom = _
    exact congrArg ModuleCat.Hom.hom (by
      change P.obj.map (homOfLE hg').op ≫ P.obj.map (homOfLE h₁).op = _
      exact (P.obj.map_comp (homOfLE hg').op (homOfLE h₁).op).symm.trans
        (congrArg (fun k => P.obj.map k) (Subsingleton.elim _ _)))
  apply isLocalizedModule_away_of_comp_mul g' r i.hom j.hom hi (hcomp.symm ▸ hmul)
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) g' h₁
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) r
      (show W ≤ basicOpen r from inf_le_right)


/-- The canonical extension of a module sheaf whose direct image is quasi-coherent
is associated to the global sections of that direct image. -/
noncomputable def restrictTildePushforwardIso (V : (Spec R).Opens) (F : V.toScheme.Modules)
    (h : ((Scheme.Modules.pushforward V.ι).obj F).IsQuasicoherent) :
    (tilde (moduleSpecΓFunctor.obj ((Scheme.Modules.pushforward V.ι).obj F))).restrict V.ι ≅
      F := by
  let M := (Scheme.Modules.pushforward V.ι).obj F
  have hM : IsIso M.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ M).mp h
  exact (Scheme.Modules.restrictFunctor V.ι).mapIso (@asIso _ _ _ _ M.fromTildeΓ hM) ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso V.ι).app F

/-- The localization property in I.1.4.1 is equivalent to the two power conditions
for extending sections and annihilating the kernel of restriction. -/
theorem localization_iff_power_conditions (M : (Spec R).Modules)
    (V : (Spec R).Opens) (f : R) (hf : basicOpen f ≤ V) :
    let P := modulesSpecToSheaf.obj M
    let res := (P.obj.map (homOfLE hf).op).hom
    IsLocalizedModule.Away f res ↔
      (∀ s, ∃ n : ℕ, ∃ t, res t = f ^ n • s) ∧
      (∀ t, res t = 0 → ∃ n : ℕ, f ^ n • t = 0) := by
  dsimp only
  let res := ((modulesSpecToSheaf.obj M).obj.map (homOfLE hf).op).hom
  constructor
  · intro h
    refine ⟨fun s => ?_, fun t ht => ?_⟩
    · obtain ⟨n, t, he⟩ := IsLocalizedModule.Away.surj res f s
      exact ⟨n, t, he.symm⟩
    · obtain ⟨⟨_, n, rfl⟩, he⟩ :=
        (IsLocalizedModule.eq_zero_iff (Submonoid.powers f) res).mp ht
      exact ⟨n, he⟩
  · rintro ⟨hlift, hzero⟩
    refine IsLocalizedModule.Away.mk_of_addCommGroup
      (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) f le_rfl)
      (fun s => ?_) hzero
    obtain ⟨n, t, he⟩ := hlift s
    exact ⟨n, t, he.symm⟩

/-- For a quasi-coherent direct image, restriction from the original domain to
any contained principal open is localization. -/
theorem principal_restrictions_of_isQuasicoherent_pushforward
    (V : (Spec R).Opens) (F : V.toScheme.Modules)
    (h : ((Scheme.Modules.pushforward V.ι).obj F).IsQuasicoherent)
    (f : R) (hf : basicOpen f ≤ V) :
    IsLocalizedModule.Away f
      ((modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)).obj.map
        (homOfLE hf).op).hom := by
  let M := (Scheme.Modules.pushforward V.ι).obj F
  let P := modulesSpecToSheaf.obj M
  have hloc := (isIso_fromTildeΓ_iff_isLocalizing M).mp
    ((isQuasicoherent_iff_isIso_fromTildeΓ M).mp h) f
  let a := P.obj.map V.leTop.op
  let m := P.obj.map (homOfLE hf).op
  have ha : IsIso a := isIso_pushforward_restriction_of_preimage_eq V F
    (le_top : V ≤ ⊤) (by simp)
  have he : a ≫ m = P.obj.map (basicOpen f).leTop.op := by
    change P.obj.map V.leTop.op ≫ P.obj.map (homOfLE hf).op = _
    exact (P.obj.map_comp V.leTop.op (homOfLE hf).op).symm.trans
      (congrArg (fun k => P.obj.map k) (Subsingleton.elim _ _))
  apply (IsLocalizedModule.comp_iff_of_bijective_right (Submonoid.powers f) a.hom
    (ConcreteCategory.bijective_of_isIso a)).mp
  change IsLocalizedModule (.powers f) (a ≫ m).hom
  exact he.symm ▸ hloc

/-- EGA I.1.4.1(a) ⇒ (c). The restriction of an associated module sheaf is
quasi-coherent. -/
theorem isQuasicoherent_of_exists_restrict_tilde (V : (Spec R).Opens)
    (F : V.toScheme.Modules) (h : ∃ M : ModuleCat R, Nonempty ((tilde M).restrict V.ι ≅ F)) :
    F.IsQuasicoherent := by
  obtain ⟨M, ⟨e⟩⟩ := h
  have hQ : ((tilde M).restrict V.ι).IsQuasicoherent := inferInstance
  exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf) e hQ

set_option backward.isDefEq.respectTransparency.types false in
private structure PowerConditions (M : (Spec R).Modules) (V : (Spec R).Opens) where
  existence (f : R) (hf : basicOpen f ≤ V) (s : Γ(M, basicOpen f)) :
    ∃ (n : ℕ) (t : Γ(M, V)), M.presheaf.map (homOfLE hf).op t = f ^ n • s
  uniqueness (f : R) (hf : basicOpen f ≤ V) (t : Γ(M, V)) :
    M.presheaf.map (.op <| homOfLE hf) t = (0 : Γ(M, basicOpen f)) →
    ∃ (n : ℕ), f ^ n • t = 0

/-
The transport of the power conditions along the principal-open isomorphism
adapts `aux_basicOpen_of_aux_restrict` from mathlib's `AlgebraicGeometry/Modules/Tilde.lean`.
Copyright (c) 2024 Weihong Xu. Released under the Apache License 2.0.
-/
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
private lemma PowerConditions.of_restrict (M : (Spec R).Modules) (g : R)
    (h : PowerConditions (M.restrict <|
        Spec.map <| CommRingCat.ofHom <| algebraMap R <| Localization.Away g) ⊤) :
      PowerConditions M (basicOpen g) := by
  let a : R ⟶ ↧(Localization.Away g) :=
    CommRingCat.ofHom <| algebraMap R _
  set ψ : Spec ↧(Localization.Away g) ⟶ Spec ↧R := Spec.map a
  set M' : (Spec ↧(Localization.Away g)).Modules := M.restrict ψ
  have heq (f : R) (hf : basicOpen f ≤ basicOpen g) :
      basicOpen f = ψ ''ᵁ basicOpen (a f) := by
    rw [← SpecMap_preimage_basicOpen, Scheme.Hom.image_preimage_eq_opensRange_inf]
    simp [a, ψ, hf]
  let iso : Γ(M.restrict ψ, ⊤) ≅ Γ(M, basicOpen g) :=
    M.restrictAppIso _ _ ≪≫ M.presheaf.mapIso (eqToIso <| by simp [ψ, a]).op
  let e (f : R) (hf : basicOpen f ≤ basicOpen g) : Γ(M', basicOpen (a f)) ≅ Γ(M, basicOpen f) :=
    M.restrictAppIso ψ (basicOpen (a f)) ≪≫ M.presheaf.mapIso (eqToIso <| heq f hf).op
  refine ⟨fun f hf s ↦ ?_, fun f hf t ht ↦ ?_⟩
  · obtain ⟨n, t, ht⟩ := h.existence (a f) le_top ((e _ hf).inv s)
    use n, iso.hom t
    have := congr((e _ hf).hom $ht)
    dsimp [M'] at this
    rw [← ConcreteCategory.comp_apply] at this
    simp only [homOfLE_leOfHom, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom,
      eqToHom_op, Iso.trans_inv, Functor.mapIso_inv, Iso.op_inv, eqToIso.inv, e, iso] at this ⊢
    simp only [homOfLE_leOfHom, Scheme.Modules.map_restrictAppIso_hom_assoc, AddCommGrpCat.hom_comp,
      AddMonoidHom.coe_comp, Function.comp_apply, ← map_pow, ψ] at this
    rw [restrictAppIso_smul_Spec] at this
    simpa [← Functor.map_comp_apply, eqToHom_comp_homOfLE_op, homOfLE_op_comp_eqToHom] using this
  · obtain ⟨n, hn⟩ := h.uniqueness (a f) le_top (iso.inv t) <| by
      simpa [M', iso, ← M.presheaf.map_comp_apply, homOfLE_op_comp_eqToHom, e] using
        congr((e _ hf).inv $ht)
    use n
    have := congr(iso.hom $hn)
    dsimp [iso, ψ] at this
    rw [eqToHom_op, map_zero, ← map_pow, restrictAppIso_smul_Spec,
      M.map_smul_Spec, Iso.inv_hom_id_apply] at this
    simpa using this

private theorem powerConditions_of_quasicoherent_restriction (M : (Spec R).Modules) (g : R)
    (h : (M.restrict (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away g))))).IsQuasicoherent) :
    PowerConditions M (basicOpen g) := by
  let Q := M.restrict (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away g))))
  have hloc : IsLocalizing (modulesSpecToSheaf.obj Q) :=
    (isIso_fromTildeΓ_iff_isLocalizing Q).mp
      ((isQuasicoherent_iff_isIso_fromTildeΓ Q).mp h)
  apply PowerConditions.of_restrict M g
  exact ⟨fun f hf => ((localization_iff_power_conditions Q ⊤ f hf).mp (hloc f)).1,
    fun f hf => ((localization_iff_power_conditions Q ⊤ f hf).mp (hloc f)).2⟩

set_option backward.isDefEq.respectTransparency false in
private theorem localization_on_quasicoherent_basicOpen (M : (Spec R).Modules) (g r : R)
    (h : (M.restrict (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away g))))).IsQuasicoherent) :
    IsLocalizedModule.Away r
      ((modulesSpecToSheaf.obj M).obj.map
        (homOfLE (inf_le_left : basicOpen g ⊓ basicOpen r ≤ basicOpen g)).op).hom := by
  let P := modulesSpecToSheaf.obj M
  let U : (Spec R).Opens := basicOpen g
  let W : (Spec R).Opens := U ⊓ basicOpen r
  let j := (P.obj.map (homOfLE (show W ≤ U from inf_le_left)).op).hom
  let e : W = basicOpen (g * r) := (basicOpen_mul g r).symm
  have hgr : basicOpen (g * r) ≤ U := basicOpen_mul_le_left _ _
  have hP := powerConditions_of_quasicoherent_restriction M g h
  have hl : IsLocalizedModule.Away (g * r) (j.comp .id) := by
    rw [LinearMap.comp_id]
    exact (isLocalizedModule_restriction_congr P (g * r) e rfl _ _).mpr <|
      (localization_iff_power_conditions M U (g * r) hgr).mpr
        ⟨hP.existence _ _, hP.uniqueness _ _⟩
  have hId : IsLocalizedModule.Away g (LinearMap.id :
      P.obj.obj (op U) →ₗ[R] P.obj.obj (op U)) :=
    IsLocalizedModule.Away.mk_of_addCommGroup
      (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) g le_rfl)
      (fun x => ⟨0, x, by simp⟩) (fun x hx => ⟨0, by simpa using hx⟩)
  exact isLocalizedModule_away_of_comp_mul g r .id j hId hl
    (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) g
      (show W ≤ basicOpen g from inf_le_left))
    (Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen (M := M) r
      (show W ≤ basicOpen r from inf_le_right))

private theorem isQuasicoherent_pushforward_of_basicCover (V : (Spec R).Opens)
    (F : V.toScheme.Modules) {ι : Type u} [Finite ι] (g : ι → R) (hg : V = ⨆ i, basicOpen (g i))
    (hQ : ∀ i, (((Scheme.Modules.pushforward V.ι).obj F).restrict
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away (g i)))))).IsQuasicoherent) :
    ((Scheme.Modules.pushforward V.ι).obj F).IsQuasicoherent := by
  let M := (Scheme.Modules.pushforward V.ι).obj F
  apply (isQuasicoherent_iff_isIso_fromTildeΓ M).mpr
  apply (isIso_fromTildeΓ_iff_isLocalizing M).mpr
  exact isLocalizing_pushforward_of_basicCover V F g hg
    (fun i f r h => localization_on_quasicoherent_basicOpen M f r
      (isQuasicoherent_restrict_basicOpen_le M (g i) f h (hQ i)))

/-- EGA I.1.4.1–2. Direct image along a quasi-compact open subset of an affine
spectrum preserves quasi-coherence. -/
theorem isQuasicoherent_pushforward (V : (Spec R).Opens)
    (hV : IsCompact (V : Set (Spec R))) (F : V.toScheme.Modules) [F.IsQuasicoherent] :
    ((Scheme.Modules.pushforward V.ι).obj F).IsQuasicoherent := by
  obtain ⟨ι, hι, g, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact V hV
  exact isQuasicoherent_pushforward_of_basicCover V F g hg <|
    fun i => isQuasicoherent_restrict_pushforward_away V F (g i)
      ((le_iSup (fun i => basicOpen (g i)) i).trans hg.ge)

/-- EGA I.1.4.2. A quasi-coherent sheaf on a quasi-compact open of an affine
spectrum is the restriction of an associated module sheaf. -/
theorem exists_restrict_tilde (V : (Spec R).Opens)
    (hV : IsCompact (V : Set (Spec R))) (F : V.toScheme.Modules) [F.IsQuasicoherent] :
    ∃ M : ModuleCat R, Nonempty ((tilde M).restrict V.ι ≅ F) :=
  ⟨_, ⟨restrictTildePushforwardIso V F (isQuasicoherent_pushforward V hV F)⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.4.1, in the original order: extension from an R-module, a finite
basic-open cover by associated modules, quasi-coherence, and the two power
conditions. Sections in the fourth condition are taken from the direct image,
so the ambient opens there represent their intersections with V. -/
theorem quasicoherentOpen_tfae (V : (Spec R).Opens) (hV : IsCompact (V : Set (Spec R)))
    (F : V.toScheme.Modules) :
    let P := modulesSpecToSheaf.obj ((Scheme.Modules.pushforward V.ι).obj F)
    List.TFAE [
      ∃ M : ModuleCat R, Nonempty ((tilde M).restrict V.ι ≅ F),
      ∃ (ι : Type u) (_ : Finite ι) (g : ι → R) (hg : V = ⨆ i, basicOpen (g i)),
        ∀ i, ∃ M : ModuleCat (Localization.Away (g i)),
          Nonempty (F.restrict (basicOpenToOpen V (g i)
            ((le_iSup (fun i => basicOpen (g i)) i).trans hg.ge)) ≅ tilde M),
      F.IsQuasicoherent,
      ∀ (f : R) (hf : basicOpen f ≤ V),
        let res := (P.obj.map (homOfLE hf).op).hom
        (∀ s, ∃ n : ℕ, ∃ t, res t = f ^ n • s) ∧
          (∀ t, res t = 0 → ∃ n : ℕ, f ^ n • t = 0)] := by
  dsimp only
  tfae_have 1 → 3 := isQuasicoherent_of_exists_restrict_tilde V F
  tfae_have 3 → 2
  | hF => by
    obtain ⟨ι, hι, g, hg⟩ := PrimeSpectrum.isBasis_basic_opens.exists_iSup_eq_of_isCompact V hV
    refine ⟨ι, hι, g, hg, fun i => ?_⟩
    let Q := F.restrict (basicOpenToOpen V (g i)
      ((le_iSup (fun i => basicOpen (g i)) i).trans hg.ge))
    have hQ : Q.IsQuasicoherent := inferInstance
    have hi : IsIso Q.fromTildeΓ := (isQuasicoherent_iff_isIso_fromTildeΓ Q).mp hQ
    exact ⟨_, ⟨(@asIso _ _ _ _ Q.fromTildeΓ hi).symm⟩⟩
  tfae_have 2 → 1
  | ⟨ι, hι, g, hg, hF⟩ => by
    refine ⟨_, ⟨restrictTildePushforwardIso V F
      (isQuasicoherent_pushforward_of_basicCover V F g hg (fun i => ?_))⟩⟩
    obtain ⟨M, ⟨e⟩⟩ := hF i
    let hgi := (le_iSup (fun i => basicOpen (g i)) i).trans hg.ge
    have hM : (tilde (R := CommRingCat.of (Localization.Away (g i))) M).IsQuasicoherent :=
      inferInstance
    exact ObjectProperty.prop_of_iso
      (SheafOfModules.isQuasicoherent (Spec (CommRingCat.of (Localization.Away (g i)))).ringCatSheaf)
      (restrictPushforwardBasicOpenIso V F (g i) hgi ≪≫ e).symm hM
  tfae_have 3 → 4
  | hF => by
    intro f hf
    exact (localization_iff_power_conditions _ V f hf).mp <|
      principal_restrictions_of_isQuasicoherent_pushforward V F
        (isQuasicoherent_pushforward V hV F) f hf
  tfae_have 4 → 1
  | hF =>
    ⟨_, ⟨restrictTildePushforwardIso V F
      (isQuasicoherent_pushforward_of_principal_restrictions V hV F
        (fun f hf => (localization_iff_power_conditions _ V f hf).mpr (hF f hf)))⟩⟩
  tfae_finish

end ProjectSinthome.EGAI.QuasicoherentOpen
