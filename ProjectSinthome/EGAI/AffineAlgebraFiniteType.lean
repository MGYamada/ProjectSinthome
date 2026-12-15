module

public import ProjectSinthome.EGAI.AffineAlgebraModules
public import ProjectSinthome.EGAI.CoherentModules.Extension

/-! Finite type and presentations of associated algebra modules in EGA I.1.3.13. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open SheafOfModules

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

local notation "A" => affineAlgebraSheaf φ
local notation "D" => PrimeSpectrum.basicOpen

set_option backward.isDefEq.respectTransparency false in
/-- The associated algebra acts on itself as the associated module of the regular module. -/
noncomputable def affineAlgebraUnitIso :
    (affineAlgebraModuleFunctor φ).obj (ModuleCat.of S S) ≅ unit (affineAlgebraSheaf φ) := by
  let P := SheafOfModules.pushforward.{u} (F := Opens.map (Spec.map φ).base)
    (𝟙 (affineAlgebraSheaf φ))
  exact P.mapIso (tildeSelf (R := S)) ≪≫ Iso.refl _

set_option backward.isDefEq.respectTransparency false in
/-- The sheaf associated to a direct sum of copies of the algebra is free
over the associated algebra sheaf. -/
noncomputable def affineAlgebraFinsuppIso (I : Type u) :
    (affineAlgebraModuleFunctor φ).obj (ModuleCat.of S (I →₀ S)) ≅
      free (R := affineAlgebraSheaf φ) I := by
  let F := affineAlgebraModuleFunctor φ
  have hF : PreservesColimitsOfSize.{u, u} F := affineAlgebraModuleFunctor_preservesColimits φ
  let c := F.mapCocone (ModuleCat.finsuppCocone S S I)
  let hc := isColimitOfPreserves F (ModuleCat.finsuppCoconeIsColimit S S I)
  let e : (Discrete.functor (fun _ : I => ModuleCat.of S S)) ⋙ F ≅
      Discrete.functor (fun _ : I => unit (affineAlgebraSheaf φ)) :=
    Discrete.natIso (fun _ => affineAlgebraUnitIso φ)
  exact IsColimit.coconePointUniqueUpToIso ((IsColimit.precomposeHomEquiv e.symm c).symm hc)
    (isColimitFreeCofan I)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def affineAlgebraModuleGeneratingSections
    (M : ModuleCat S) {I : Type u} (x : I → M) (hx : Submodule.span S (Set.range x) = ⊤) :
    ((affineAlgebraModuleFunctor φ).obj M).GeneratingSections := by
  let a := ModuleCat.ofHom (Finsupp.linearCombination S x)
  have ha : Epi a := (ModuleCat.epi_iff_surjective _).mpr (LinearMap.range_eq_top.mp (by
    change (Finsupp.linearCombination S x).range = ⊤
    rw [Finsupp.range_linearCombination, hx]))
  let F := affineAlgebraModuleFunctor φ
  have hF : PreservesColimitsOfSize.{u, u} F := affineAlgebraModuleFunctor_preservesColimits φ
  let b := (affineAlgebraFinsuppIso φ I).inv ≫ F.map a
  have hb : Epi b := inferInstance
  exact
    { I := I
      s := (F.obj M).freeHomEquiv b
      epi := by
        change Epi ((F.obj M).freeHomEquiv.symm ((F.obj M).freeHomEquiv b))
        rw [Equiv.symm_apply_apply]
        exact hb }

set_option backward.isDefEq.respectTransparency false in
/-- A finite module yields finitely many global generators over the associated
algebra sheaf. -/
theorem affineAlgebraModuleFunctor_finiteGeneratingSections
    (M : ModuleCat S) [Module.Finite S M] :
    ∃ G : ((affineAlgebraModuleFunctor φ).obj M).GeneratingSections, G.IsFiniteType := by
  obtain ⟨n, x, hx⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.finite_def.mp (show Module.Finite S M from inferInstance))
  let I := ULift.{u} (Fin n)
  let y : I → M := fun i => x i.down
  have hy : Set.range y = Set.range x := by
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i.down, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨ULift.up i, rfl⟩
  exact ⟨affineAlgebraModuleGeneratingSections φ M y (hy ▸ hx),
    ⟨by change Finite I; infer_instance⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite module yields a sheaf of finite type over the associated algebra. -/
theorem affineAlgebraModuleFunctor_isFiniteType (M : ModuleCat S) [Module.Finite S M] :
    ((affineAlgebraModuleFunctor φ).obj M).IsFiniteType := by
  obtain ⟨G, hG⟩ := affineAlgebraModuleFunctor_finiteGeneratingSections φ M
  constructor
  let σ := G.localGeneratorsData
  refine ⟨σ, LocalGeneratorsData.IsFiniteType.mk (p := σ) ?_⟩
  exact fun i => ⟨hG.finite⟩

set_option backward.isDefEq.respectTransparency false in
/-- The module sheaf associated to an algebra module has a presentation over
the associated algebra. -/
noncomputable def affineAlgebraModuleFunctor_presentation (M : ModuleCat S) :
    ((affineAlgebraModuleFunctor φ).obj M).Presentation := by
  let F := affineAlgebraModuleFunctor φ
  let I := (M : Type u)
  let a := ModuleCat.ofHom (Finsupp.linearCombination S (id : I → M))
  let e := (affineAlgebraFinsuppIso φ I).symm
  let G := affineAlgebraModuleGeneratingSections φ M (id : I → M) (by simp)
  have hG : G.π = e.hom ≫ F.map a := by
    change (F.obj M).freeHomEquiv.symm ((F.obj M).freeHomEquiv (e.hom ≫ F.map a)) =
      e.hom ≫ F.map a
    exact Equiv.symm_apply_apply _ _
  have hF : F.PreservesHomology := affineAlgebraModuleFunctor_preservesHomology φ
  have hp := F.preservesFiniteLimits_of_preservesHomology
  let K : ModuleCat S := kernel a
  let h : kernel G.π ≅ F.obj K :=
    kernel.mapIso _ _ e (Iso.refl _) (by
      change G.π ≫ 𝟙 (F.obj M) = _
      rw [Category.comp_id, hG]) ≪≫ (PreservesKernel.iso F a).symm
  let H := affineAlgebraModuleGeneratingSections φ K (I := (K : Type u)) (fun x => x) (by simp)
  exact ⟨G, H.equivOfIso h.symm⟩

theorem affineAlgebraModuleFunctor_isQuasicoherent (M : ModuleCat S) :
    ((affineAlgebraModuleFunctor φ).obj M).IsQuasicoherent :=
  (affineAlgebraModuleFunctor_presentation φ M).isQuasicoherent

set_option backward.isDefEq.respectTransparency false in
private theorem basicCoverGeneratingSections (F : SheafOfModules.{u} A) (hF : F.IsFiniteType) :
    ∃ (I : Type u) (_ : Finite I) (g : I → R),
      IsOpenCover (fun i => D (g i)) ∧
        ∀ i, ∃ G : (F.over (D (g i))).GeneratingSections, G.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hF.exists_localGeneratorsData
  have hcover := (Opens.coversTop_iff (Spec R) σ.X).mp σ.coversTop
  obtain ⟨s, hs⟩ := CoherentModules.exists_finite_basic_refinement (⊤ : (Spec R).Opens)
    (by simpa using (isCompact_univ (X := PrimeSpectrum R))) σ.X hcover.ge
  let g (i : s) : R := i.val.2.val
  have hU : IsOpenCover (fun i : s => D (g i)) := by
    apply top_unique
    intro x _
    have hx : x ∈ s.sup (fun i => D i.2.1) := hs (Opens.mem_top x)
    rw [Finset.sup_eq_iSup, Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Opens.mem_iSup] at hi ⊢
    obtain ⟨his, hx⟩ := hi
    exact ⟨⟨i, his⟩, hx⟩
  refine ⟨s, inferInstance, g, hU, fun i => ?_⟩
  let k : D (g i) ⟶ σ.X i.val.1 := homOfLE i.val.2.property
  exact ⟨(σ.generators i.val.1).map (overMap A k) (overMapUnitIso k).symm,
    ⟨(hσ.isFiniteType i.val.1).finite⟩⟩

private noncomputable abbrev idOver (U : (Spec R).Opens) : Over U := Over.mk (𝟙 U)

set_option maxHeartbeats 500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem epi_over_of_lift {F H : SheafOfModules.{u} A}
    (U : (Spec R).Opens) (a : F ⟶ H) (G : (H.over U).GeneratingSections)
    (h : ∀ j, ∃ x : F.val.obj (op U), a.val.app (op U) x = (G.s j).val (op (idOver U))) :
    Epi ((overFunctor A U).map a) := by
  classical
  let a' := (overFunctor A U).map a
  let e := Over.mkIdTerminal (X := U)
  choose m hm using h
  let m' (j : G.I) : (F.over U).val.obj (op (idOver U)) := m j
  let T (j : G.I) : (F.over U).sections :=
    (F.over U).val.sectionsMk
      (fun W => (F.over U).val.map (e.from W.unop).op (m' j))
      (by
        intro V W k
        let l := (e.from V.unop).op
        have hcomp : l ≫ k = (e.from W.unop).op := by
          change (e.from V.unop).op ≫ k.unop.op = _
          rw [← op_comp]
          exact congrArg Quiver.Hom.op (e.hom_ext _ _)
        exact (PresheafOfModules.map_comp_apply (F.over U).val l k (m' j)).symm.trans
          (congrArg (fun l' : op (idOver U) ⟶ W => (F.over U).val.map l' (m' j)) hcomp))
  have hT (j : G.I) : (T j).val (op (idOver U)) = m j := by
    change (F.over U).val.presheaf.map (e.from (idOver U)).op (m j) = m j
    rw [show e.from (idOver U) = 𝟙 _ from e.hom_ext _ _, op_id]
    exact congrArg (fun a => a (m' j)) ((F.over U).val.presheaf.map_id _)
  let b := (F.over U).freeHomEquiv.symm T
  have heq : b ≫ a' = G.π := by
    apply (H.over U).freeHomEquiv.injective
    rw [show b = (F.over U).freeHomEquiv.symm T from rfl, freeHomEquiv_symm_comp]
    funext j
    simp only [Equiv.apply_symm_apply]
    apply PresheafOfModules.sections_ext
    intro W
    have htop : (sectionsMap a' (T j)).val (op (idOver U)) = (G.s j).val (op (idOver U)) := by
      change a.val.app (op U) ((T j).val (op (idOver U))) = _
      rw [hT]
      exact hm j
    rw [← (sectionsMap a' (T j)).2 (e.from W.unop).op, ← (G.s j).2 (e.from W.unop).op]
    exact congrArg ((H.over U).val.map (e.from W.unop).op) htop
  have : Epi (b ≫ a') := by rw [heq]; exact G.epi
  exact epi_of_epi b a'

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebra_isIso_of_overIso {F H : SheafOfModules.{u} A}
    {I : Type u} (U : I → (Spec R).Opens) (hU : IsOpenCover U) (a : F ⟶ H)
    (h : ∀ i, IsIso ((overFunctor A (U i)).map a)) : IsIso a := by
  let K := SheafOfModules.toSheaf.{u} A
  let b := K.map a
  have hb : IsIso b := by
    apply (CategoryTheory.Sheaf.isLocallyBijective_iff_isIso b).mp
    have hbij (V : (Spec R).Opens) (i : I) (hi : V ≤ U i) :
        Function.Bijective (b.hom.app (op V)) := by
      let W : Over (U i) := Over.mk (homOfLE hi)
      let j := (SheafOfModules.evaluation ((A).over (U i)) (op W)).mapIso
        (@asIso _ _ _ _ ((overFunctor A (U i)).map a) (h i))
      exact ConcreteCategory.bijective_of_isIso j.hom
    constructor
    · constructor
      intro V x y hxy
      rw [Opens.mem_grothendieckTopology]
      intro p hp
      obtain ⟨i, hi⟩ := hU.exists_mem p
      let W := V.unop ⊓ U i
      let k : W ⟶ V.unop := homOfLE inf_le_left
      refine ⟨W, k, ?_, hp, hi⟩
      apply (hbij W i inf_le_right).1
      exact (NatTrans.naturality_apply b.hom k.op x).trans
        ((congrArg (H.val.presheaf.map k.op) hxy).trans
          (NatTrans.naturality_apply b.hom k.op y).symm)
    · constructor
      intro V x
      rw [Opens.mem_grothendieckTopology]
      intro p hp
      obtain ⟨i, hi⟩ := hU.exists_mem p
      let W := V ⊓ U i
      let k : W ⟶ V := homOfLE inf_le_left
      exact ⟨W, k, (hbij W i inf_le_right).2 (H.val.presheaf.map k.op x), hp, hi⟩
  exact isIso_of_reflects_iso a K

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Finite type over the associated algebra sheaf implies finite generation over
the algebra of global sections. -/
theorem moduleFinite_of_affineAlgebraModuleFunctor_isFiniteType (M : ModuleCat S)
    (hM : ((affineAlgebraModuleFunctor φ).obj M).IsFiniteType) : Module.Finite S M := by
  classical
  let L := affineAlgebraModuleFunctor φ
  let F := L.obj M
  let Z := (affineAlgebraModulesToSheaf φ).obj F
  let Γ := Z.obj.obj (op ⊤)
  let e := affineModuleGlobalSectionsIso φ M
  obtain ⟨I, hI, g, hcover, G⟩ := basicCoverGeneratingSections φ F hM
  choose G hG using G
  have hlocal : (underlyingAffineModule φ F).IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      ((affineAlgebraModuleRestrictScalarsIso φ).app M).symm
      (inferInstance : (tilde ((ModuleCat.restrictScalars φ.hom).obj M)).IsQuasicoherent)
  let ρ (i : I) := (Z.obj.map (D (g i)).leTop.op).hom
  have hl (i : I) : IsLocalizedModule (.powers (φ (g i))) (ρ i) :=
    isLocalizing_affineAlgebraModule φ F hlocal (g i)
  have hn (i : I) (j : (G i).I) : ∃ m : Γ, ∃ d : Submonoid.powers (φ (g i)),
      IsLocalizedModule.mk' (ρ i) m d = ((G i).s j).val (op (idOver (D (g i)))) := by
    obtain ⟨⟨m, d⟩, hd⟩ := IsLocalizedModule.mk'_surjective (.powers (φ (g i))) (ρ i)
      (show Z.obj.obj (op (D (g i))) from (G i).s j |>.val (op (idOver (D (g i)))))
    exact ⟨m, d, hd⟩
  choose m d hmd using hn
  let P := Submodule.span S (Set.range (fun j : (i : I) × (G i).I => e.hom (m j.1 j.2)))
  have hfin (i : I) : Finite (G i).I := (hG i).finite
  have hP : P.FG := Submodule.fg_span (Set.finite_range _)
  let N := ModuleCat.of S P
  let p : N ⟶ M := ModuleCat.ofHom P.subtype
  let a := L.map p
  have hL : L.PreservesHomology := affineAlgebraModuleFunctor_preservesHomology φ
  have hp : Mono p := (ModuleCat.mono_iff_injective _).mpr P.subtype_injective
  have ha : Mono a := L.map_mono p
  let F' := L.obj N
  let Z' := (affineAlgebraModulesToSheaf φ).obj F'
  have hlocal' : (underlyingAffineModule φ F').IsQuasicoherent :=
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
      ((affineAlgebraModuleRestrictScalarsIso φ).app N).symm
      (inferInstance : (tilde ((ModuleCat.restrictScalars φ.hom).obj N)).IsQuasicoherent)
  let ρ' (i : I) := (Z'.obj.map (D (g i)).leTop.op).hom
  have hl' (i : I) : IsLocalizedModule (.powers (φ (g i))) (ρ' i) :=
    isLocalizing_affineAlgebraModule φ F' hlocal' (g i)
  have hh (i : I) : IsIso ((overFunctor A (D (g i))).map a) := by
    let J := overFunctor A (D (g i))
    have hJ : J.IsRightAdjoint := inferInstanceAs
      (SheafOfModules.pushforward.{u} (F := Over.forget (D (g i))) (𝟙 ((A).over (D (g i))))).IsRightAdjoint
    have hm : Mono (J.map a) := J.map_mono a
    have hepi : Epi (J.map a) := by
      apply epi_over_of_lift φ _ a (G i)
      intro j
      let v : N := ⟨e.hom (m i j), Submodule.subset_span ⟨⟨i, j⟩, rfl⟩⟩
      let e' := affineModuleGlobalSectionsIso φ N
      let b := (affineAlgebraModulesToSheaf φ).map a
      have hv : b.hom.app (op ⊤) (e'.inv v) = m i j := by
        apply (ConcreteCategory.bijective_of_isIso e.hom).1
        have hnat := affineGlobalSectionsIso_natural φ p
        have h₀ := congrArg (fun k => k (e'.inv v)) hnat
        change e.hom (b.hom.app (op ⊤) (e'.inv v)) =
          p (e'.hom (e'.inv v)) at h₀
        exact h₀.trans (congrArg p (Iso.inv_hom_id_apply e' v))
      let y : Z'.obj.obj (op (D (g i))) :=
        IsLocalizedModule.mk' (ρ' i) (e'.inv v) (d i j)
      refine ⟨(show F'.val.obj (op (D (g i))) from y), ?_⟩
      change (b.hom.app (op (D (g i)))) (IsLocalizedModule.mk' (ρ' i) (e'.inv v) (d i j)) = _
      rw [← hmd]
      apply IsLocalizedModule.smul_injective (ρ i) (d i j)
      let b' := (b.hom.app (op (D (g i)))).hom
      have hu := b'.map_smul (d i j : S) (IsLocalizedModule.mk' (ρ' i) (e'.inv v) (d i j))
      change (d i j : S) • b' (IsLocalizedModule.mk' (ρ' i) (e'.inv v) (d i j)) =
        (d i j : S) • IsLocalizedModule.mk' (ρ i) (m i j) (d i j)
      rw [← hu]
      change b' ((d i j) • IsLocalizedModule.mk' (ρ' i) (e'.inv v) (d i j)) =
        (d i j) • IsLocalizedModule.mk' (ρ i) (m i j) (d i j)
      rw [IsLocalizedModule.mk'_cancel', IsLocalizedModule.mk'_cancel']
      exact (NatTrans.naturality_apply b.hom (D (g i)).leTop.op (e'.inv v)).trans
        (congrArg (ρ i) hv)
    exact isIso_of_mono_of_epi (J.map a)
  have hiso := affineAlgebra_isIso_of_overIso φ _ hcover a hh
  let b := (affineAlgebraModulesToSheaf φ).map a
  have hb : IsIso (b.hom.app (op ⊤)) := inferInstance
  have hsurj : Function.Surjective p.hom := by
    intro x
    obtain ⟨y, hy⟩ := (ConcreteCategory.bijective_of_isIso (b.hom.app (op ⊤))).2 (e.inv x)
    let ey := (affineModuleGlobalSectionsIso φ N).hom y
    have hnat := congrArg (fun k => k y) (affineGlobalSectionsIso_natural φ p)
    refine ⟨ey, ?_⟩
    exact hnat.symm.trans ((congrArg e.hom hy).trans (Iso.inv_hom_id_apply e x))
  have hN : Module.Finite S N := Module.Finite.of_fg hP
  exact Module.Finite.of_surjective p.hom hsurj

/-- EGA I.1.3.13, finite generation over the algebra is equivalent to
finite type over its associated algebra sheaf. -/
theorem affineAlgebraModuleFunctor_isFiniteType_iff (M : ModuleCat S) :
    ((affineAlgebraModuleFunctor φ).obj M).IsFiniteType ↔ Module.Finite S M :=
  ⟨moduleFinite_of_affineAlgebraModuleFunctor_isFiniteType φ M,
    fun _ => affineAlgebraModuleFunctor_isFiniteType φ M⟩

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
