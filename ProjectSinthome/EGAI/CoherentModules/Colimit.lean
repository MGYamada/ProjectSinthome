module

public import ProjectSinthome.EGAI.CoherentModules.Extension
public import Mathlib.RingTheory.TensorProduct.DirectLimitFG

/-! Filtered colimits of coherent submodules in EGA I.1.5.4. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace ProjectSinthome.EGAI.CoherentModules

variable {R : CommRingCat.{u}}

/-- The directed index of finitely generated submodules. -/
abbrev FiniteSubmodule (M : ModuleCat R) := {P : Submodule R M // P.FG}

/-- The diagram of finitely generated submodules with the inclusion maps. -/
@[expose]
def finiteSubmoduleDiagram (M : ModuleCat R) : FiniteSubmodule M ⥤ ModuleCat R :=
  ModuleCat.directLimitDiagram (fun i : FiniteSubmodule M => i.val)
    (fun ⦃_i _j⦄ h => Submodule.inclusion h)

/-- The cocone whose maps are the inclusions into the original module. -/
@[expose]
def finiteSubmoduleCocone (M : ModuleCat R) : Cocone (finiteSubmoduleDiagram M) where
  pt := M
  ι :=
    { app := fun i => ModuleCat.ofHom i.val.subtype
      naturality := by
        intro i j f
        ext x
        rfl }

/-- A module is the filtered colimit of its finitely generated submodules. -/
noncomputable def finiteSubmoduleCoconeIsColimit (M : ModuleCat R) :
    IsColimit (finiteSubmoduleCocone M) := by
  classical
  refine IsColimit.ofIsoColimit (ModuleCat.directLimitIsColimit (fun i : FiniteSubmodule M => i.val)
    (fun ⦃_i _j⦄ h => Submodule.inclusion h)) ?_
  refine Cocone.ext (Submodule.FG.directLimit R M).toModuleIso (fun i => ?_)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (Submodule.FG.directLimit R M)
    (Module.DirectLimit.of R (FiniteSubmodule M) (fun j => j.val)
      (fun ⦃_j _k⦄ h => Submodule.inclusion h) i x) = x.val
  simp only [Submodule.FG.directLimit]
  erw [Module.DirectLimit.lift_of]
  · rfl
  · intros
    rfl

private noncomputable def globalSectionsTildeIso (F : (Spec R).Modules) [F.IsQuasicoherent] :
    tilde (moduleSpecΓFunctor.obj F) ≅ F :=
  @asIso _ _ _ _ F.fromTildeΓ (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F)

/-- The cocone of finite submodule sheaves of a quasi-coherent sheaf on an affine spectrum. -/
@[expose]
noncomputable def finiteSubsheafCocone (F : (Spec R).Modules) :
    Cocone (finiteSubmoduleDiagram (moduleSpecΓFunctor.obj F) ⋙ tilde.functor R) :=
  ((tilde.functor R).mapCocone
    (finiteSubmoduleCocone (moduleSpecΓFunctor.obj F))).extend F.fromTildeΓ

/-- EGA I.1.5.4. The associated sheaves of the finite submodules of the global
sections form a filtered colimit with the quasi-coherent sheaf as its point. -/
noncomputable def finiteSubsheafCoconeIsColimit (F : (Spec R).Modules) [F.IsQuasicoherent] :
    IsColimit (finiteSubsheafCocone F) := by
  have : PreservesColimitsOfSize.{u, u} (tilde.functor R) :=
    (tilde.adjunction (R := R)).leftAdjoint_preservesColimits
  exact IsColimit.ofIsoColimit
    (isColimitOfPreserves (tilde.functor R) (finiteSubmoduleCoconeIsColimit _))
    (Cocone.ext (globalSectionsTildeIso F) fun _ => rfl)

theorem finiteSubsheafCocone_leg (F : (Spec R).Modules)
    (i : FiniteSubmodule (moduleSpecΓFunctor.obj F)) :
    (finiteSubsheafCocone F).ι.app i =
      (tilde.functor R).map (ModuleCat.ofHom i.val.subtype) ≫ F.fromTildeΓ :=
  rfl

/-- Over a Noetherian ring the terms of the filtered colimit are locally
finitely presented, and the canonical maps to the colimit sheaf are monic. -/
theorem finiteSubsheafCocone_isFinitePresentation_mono [IsNoetherianRing R]
    (F : (Spec R).Modules) [F.IsQuasicoherent] (i : FiniteSubmodule (moduleSpecΓFunctor.obj F)) :
    (tilde (ModuleCat.of R i.val)).IsFinitePresentation ∧ Mono ((finiteSubsheafCocone F).ι.app i) := by
  have : Module.Finite R i.val := Module.Finite.of_fg i.property
  refine ⟨tilde_isFinitePresentation, ?_⟩
  have hIncl : Mono (ModuleCat.ofHom i.val.subtype) :=
    (ModuleCat.mono_iff_injective _).mpr i.val.subtype_injective
  have hTilde : Mono ((tilde.functor R).map (ModuleCat.ofHom i.val.subtype)) :=
    @Functor.map_mono _ _ _ _ (tilde.functor R) _ _ _ _ hIncl
  have hCounit : IsIso F.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent F
  have hMono : Mono F.fromTildeΓ := IsIso.mono_of_iso F.fromTildeΓ
  rw [finiteSubsheafCocone_leg]
  exact @mono_comp _ _ _ _ _ _ hTilde _ hMono

set_option backward.isDefEq.respectTransparency false in
/-- The terms of the colimit are coherent subsheaves in the sense of EGA. -/
theorem finiteSubsheafCocone_isCoherent_mono [IsNoetherianRing R]
    (F : (Spec R).Modules) [F.IsQuasicoherent] (i : FiniteSubmodule (moduleSpecΓFunctor.obj F)) :
    IsCoherent (tilde (ModuleCat.of R i.val)) ∧ Mono ((finiteSubsheafCocone F).ι.app i) := by
  obtain ⟨h, hm⟩ := finiteSubsheafCocone_isFinitePresentation_mono F i
  let M : (Spec R).Modules := tilde (ModuleCat.of R i.val)
  have hp : M.IsFinitePresentation := h
  have ht : M.IsFiniteType := inferInstance
  exact ⟨isCoherent_of_isFiniteType_of_isQuasicoherent ht, hm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isFiniteType_of_iso {X : Scheme.{u}} {F G : X.Modules}
    (e : F ≅ G) (hF : F.IsFiniteType) : G.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hF.exists_localGeneratorsData
  let τ : SheafOfModules.LocalGeneratorsData.{u} G := {
    I := σ.I
    X := σ.X
    coversTop := σ.coversTop
    generators := fun i =>
      (σ.generators i).equivOfIso
        ((SheafOfModules.overFunctor X.ringCatSheaf (σ.X i)).mapIso e)
  }
  constructor
  refine ⟨τ, SheafOfModules.LocalGeneratorsData.IsFiniteType.mk (p := τ) ?_⟩
  intro i
  exact ⟨(hσ.isFiniteType i).finite⟩

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent submodule with finite global sections appears as one of the
finite-submodule terms in the canonical coherent colimit cocone. -/
private theorem finiteGlobalSectionsSubobject_occurs
    (G F : (Spec R).Modules) [G.IsQuasicoherent] [F.IsQuasicoherent]
    (hG : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj G))
    (m : G ⟶ F) [Mono m] :
    ∃ i : FiniteSubmodule ((moduleSpecΓFunctor (R := R)).obj F),
      ∃ e : G ≅ tilde (ModuleCat.of R i.val),
        e.hom ≫ (finiteSubsheafCocone F).ι.app i = m := by
  let Γ := moduleSpecΓFunctor (R := R)
  let a : Γ.obj G ⟶ Γ.obj F := Γ.map m
  let _ : PreservesLimitsOfSize.{u, u} Γ :=
    (tilde.adjunction (R := R)).rightAdjoint_preservesLimits
  have ha : Mono a := by infer_instance
  have hai : Function.Injective a.hom := (ModuleCat.mono_iff_injective a).mp ha
  let P : Submodule R (Γ.obj F) := a.hom.range
  have hP : P.FG := by
    dsimp [P]
    exact Submodule.fg_range a.hom
  let i : FiniteSubmodule (Γ.obj F) := ⟨P, hP⟩
  let eR : Γ.obj G ≅ ModuleCat.of R P :=
    (LinearEquiv.ofInjective a.hom hai).toModuleIso
  have heR : eR.hom ≫ ModuleCat.ofHom P.subtype = a := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    rfl
  let eG : G ≅ tilde (Γ.obj G) := (asIso G.fromTildeΓ).symm
  let e : G ≅ tilde (ModuleCat.of R i.val) := eG ≪≫ (tilde.functor R).mapIso eR
  refine ⟨i, e, ?_⟩
  rw [finiteSubsheafCocone_leg]
  change (eG.hom ≫ (tilde.functor R).map eR.hom) ≫
      (tilde.functor R).map (ModuleCat.ofHom P.subtype) ≫ F.fromTildeΓ = m
  have hfac : (tilde.functor R).map eR.hom ≫
      (tilde.functor R).map (ModuleCat.ofHom P.subtype) = (tilde.functor R).map a := by
    rw [← Functor.map_comp, heR]
  have hn := Scheme.Modules.fromTildeΓNatTrans.naturality m
  have hn' : (tilde.functor R).map a ≫ F.fromTildeΓ = G.fromTildeΓ ≫ m := by
    change (tilde.functor R).map a ≫ F.fromTildeΓ = G.fromTildeΓ ≫ m at hn
    exact hn
  have hIso : (asIso G.fromTildeΓ).inv ≫ G.fromTildeΓ = 𝟙 G :=
    (asIso G.fromTildeΓ).inv_hom_id
  calc
    (eG.hom ≫ (tilde.functor R).map eR.hom) ≫
        (tilde.functor R).map (ModuleCat.ofHom P.subtype) ≫ F.fromTildeΓ =
      eG.hom ≫ ((tilde.functor R).map eR.hom ≫
        (tilde.functor R).map (ModuleCat.ofHom P.subtype)) ≫ F.fromTildeΓ := by simp only [Category.assoc]
    _ = eG.hom ≫ (tilde.functor R).map a ≫ F.fromTildeΓ := by rw [hfac]
    _ = (asIso G.fromTildeΓ).inv ≫ G.fromTildeΓ ≫ m := by
      rw [show eG.hom = (asIso G.fromTildeΓ).inv by rfl, hn']
    _ = m := by rw [← Category.assoc, hIso, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Every coherent subobject of an affine quasi-coherent sheaf
occurs, up to its canonical subobject isomorphism, as a finite-submodule term. -/
theorem coherentSubobject_occurs
    [IsNoetherianRing R] (G F : (Spec R).Modules)
    (hG : IsCoherent G) [F.IsQuasicoherent]
    (m : G ⟶ F) [Mono m] :
    ∃ i : FiniteSubmodule ((moduleSpecΓFunctor (R := R)).obj F),
      ∃ e : G ≅ tilde (ModuleCat.of R i.val),
        e.hom ≫ (finiteSubsheafCocone F).ι.app i = m := by
  let _ : G.IsQuasicoherent := hG.isQuasicoherent
  let eG : G ≅ tilde ((moduleSpecΓFunctor (R := R)).obj G) :=
    (asIso G.fromTildeΓ).symm
  have hT : (tilde ((moduleSpecΓFunctor (R := R)).obj G)).IsFiniteType :=
    isFiniteType_of_iso eG hG.1
  have hM : Module.Finite R ((moduleSpecΓFunctor (R := R)).obj G) :=
    moduleFinite_of_tilde_isFiniteType hT
  exact finiteGlobalSectionsSubobject_occurs G F hM m

end ProjectSinthome.EGAI.CoherentModules
