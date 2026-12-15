module

public import ProjectSinthome.EGAI.AssociatedSheaf.Exact
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Finite presentations of associated sheaves in EGA I (1960), §1.5. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ProjectSinthome.EGAI.AssociatedSheaf

namespace ProjectSinthome.EGAI.CoherentModules

universe u

variable {A : CommRingCat.{u}} {M : ModuleCat.{u} A}

/-- A finite module over a Noetherian ring gives a finite global presentation
of its associated module sheaf. This is the presentation-theoretic bridge used
in EGA I (1.5.1)(c) ⇒ (a); it records finite generators and finite relations
before passing to the local sheaf-level predicate. -/
theorem exists_finite_presentation_tilde [IsNoetherianRing A] [Module.Finite A M] :
    ∃ P : SheafOfModules.Presentation (AlgebraicGeometry.tilde M), P.IsFinite := by
  classical
  obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.finite_def.mp (show Module.Finite A M from inferInstance))
  let s : Set M := Set.range v
  have hs : Submodule.span A s = ⊤ := hv
  have : Finite s := Set.finite_range v
  let K : Submodule A (s →₀ A) :=
    LinearMap.ker (Finsupp.linearCombination A (Subtype.val : s → M))
  have hK : K.FG := by
    have : Module.Finite A (s →₀ A) := inferInstance
    have : IsNoetherian A (s →₀ A) :=
      isNoetherian_of_isNoetherianRing_of_finite A (s →₀ A)
    exact IsNoetherian.noetherian K
  obtain ⟨m, w, hw⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hK
  let t : Set (s →₀ A) := Set.range w
  have ht : Submodule.span A t = K := hw
  have : Finite t := Set.finite_range w
  let P := AlgebraicGeometry.presentationTilde M s hs t ht
  have hP : P.IsFinite := by
    refine { isFiniteType_generators := ?_, isFiniteType_relations := ?_ }
    · exact ⟨by change Finite s; infer_instance⟩
    · exact ⟨by change Finite t; infer_instance⟩
  exact ⟨P, hP⟩

/-- An associated sheaf with finitely many generating global sections comes from a finite module. -/
theorem moduleFinite_of_tilde_generatingSections (G : (tilde M).GeneratingSections)
    (hG : G.IsFiniteType) : Module.Finite A M := by
  have : Finite G.I := hG.finite
  let L := ModuleCat.of A (G.I →₀ A)
  have : Module.Finite A L := inferInstance
  let e : tilde L ≅ SheafOfModules.free G.I := tildeFinsupp G.I
  let g : tilde L ⟶ tilde M := e.hom ≫ G.π
  let f : L ⟶ M := tilde.fullyFaithfulFunctor.preimage g
  have hf : Epi ((tilde.functor A).map f) := by
    have hfg : (tilde.functor A).map f = g := tilde.fullyFaithfulFunctor.map_preimage g
    rw [hfg]
    have : IsIso e.hom := e.isIso_hom
    have he : Epi e.hom := IsIso.epi_of_iso e.hom
    exact @epi_comp _ _ _ _ _ e.hom he G.π G.epi
  have : Epi f := (tilde.functor A).epi_of_epi_map hf
  exact Module.Finite.of_surjective f.hom ((ModuleCat.epi_iff_surjective f).mp inferInstance)

/-- EGA I.1.3.9, finite generation is equivalent to generation of the associated
sheaf by finitely many global sections. -/
theorem moduleFinite_iff_tilde_finite_generatingSections :
    Module.Finite A M ↔ ∃ G : (tilde M).GeneratingSections, G.IsFiniteType := by
  constructor
  · intro hM
    obtain ⟨n, v, hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (Module.finite_def.mp hM)
    let s : Set M := Set.range v
    have hs : Submodule.span A s = ⊤ := hv
    have : Finite s := Set.finite_range v
    let K := LinearMap.ker (Finsupp.linearCombination A (Subtype.val : s → M))
    let P := presentationTilde M s hs (K : Set (s →₀ A)) (Submodule.span_eq K)
    refine ⟨P.generators, ⟨?_⟩⟩
    change Finite s
    infer_instance
  · rintro ⟨G, hG⟩
    exact moduleFinite_of_tilde_generatingSections G hG

/-- A finite global presentation of an associated sheaf gives a finite module. -/
theorem moduleFinite_of_tilde_presentation (P : SheafOfModules.Presentation (tilde M))
    (hP : P.IsFinite) : Module.Finite A M :=
  moduleFinite_of_tilde_generatingSections P.generators hP.isFiniteType_generators

/-- A finite global presentation gives a locally finitely presented sheaf. -/
theorem isFinitePresentation_of_finite_presentation {X : Scheme.{u}} {F : X.Modules}
    (P : F.Presentation) (hP : P.IsFinite) : F.IsFinitePresentation := by
  let q := P.quasicoherentData
  constructor
  refine ⟨q, ?_⟩
  constructor
  intro i
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · change Finite P.generators.I
    exact hP.isFiniteType_generators.finite
  · change Finite P.relations.I
    exact hP.isFiniteType_relations.finite

/-- The associated sheaf of a finite module over a Noetherian ring is locally finitely presented. -/
theorem tilde_isFinitePresentation [IsNoetherianRing A] [Module.Finite A M] :
    (tilde M).IsFinitePresentation := by
  obtain ⟨P, hP⟩ := exists_finite_presentation_tilde (M := M)
  exact isFinitePresentation_of_finite_presentation P hP

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an open immersion preserves the finiteness of a global presentation. -/
theorem isFinite_presentationRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f]
    {F : Y.Modules} (P : F.Presentation) (hP : P.IsFinite) :
    (Scheme.Modules.presentationRestrict f P).IsFinite := by
  refine ⟨⟨?_⟩, ⟨?_⟩⟩
  · change Finite P.generators.I
    exact hP.isFiniteType_generators.finite
  · change Finite P.relations.I
    exact hP.isFiniteType_relations.finite

/-- EGA I.1.5.1(c), the restriction of a finite associated module sheaf on a
Noetherian affine spectrum is locally finitely presented. -/
theorem restrict_tilde_isFinitePresentation [IsNoetherianRing A] [Module.Finite A M]
    {X : Scheme.{u}} (f : X ⟶ Spec A) [IsOpenImmersion f] :
    ((tilde M).restrict f).IsFinitePresentation := by
  obtain ⟨P, hP⟩ := exists_finite_presentation_tilde (M := M)
  exact isFinitePresentation_of_finite_presentation
    (Scheme.Modules.presentationRestrict f P) (isFinite_presentationRestrict f P hP)

section Noetherian

variable [IsNoetherianRing A]

/-- As a module on itself, the structure sheaf of a Noetherian affine
spectrum admits a local finite presentation. -/
theorem structureSheaf_isFinitePresentation :
    (SheafOfModules.unit (Spec A).ringCatSheaf).IsFinitePresentation := by
  change SheafOfModules.isFinitePresentation (Spec A).ringCatSheaf _
  exact (SheafOfModules.isFinitePresentation (Spec A).ringCatSheaf).prop_of_iso
    (tildeSelf (R := A)) (tilde_isFinitePresentation (M := ModuleCat.of A A))

/-- Every map from a finite free sheaf into an associated sheaf over a Noetherian
ring has a kernel generated by finitely many global sections. -/
theorem kernel_free_tilde_finiteGeneratingSections {M : ModuleCat A}
    (ι : Type u) [Finite ι]
    (f : SheafOfModules.free ι ⟶ tilde M) :
    ∃ G : (kernel f).GeneratingSections, G.IsFiniteType := by
  let L := ModuleCat.of A (ι →₀ A)
  let e := tildeFinsupp (R := A) ι
  let g : L ⟶ M := tilde.fullyFaithfulFunctor.preimage (e.hom ≫ f)
  have hfg : (tilde.functor A).map g = e.hom ≫ f :=
    tilde.fullyFaithfulFunctor.map_preimage (e.hom ≫ f)
  let P := ModuleCat.of A (LinearMap.ker g.hom)
  have : Module.Finite A P := by
    change Module.Finite A (LinearMap.ker g.hom)
    exact Module.Finite.of_fg (IsNoetherian.noetherian _)
  have : Module.Finite A (↑(kernel g : ModuleCat A)) := Module.Finite.of_surjective
    (ModuleCat.kernelIsoKer g).inv.hom ((ModuleCat.epi_iff_surjective _).mp inferInstance)
  obtain ⟨G, hG⟩ := moduleFinite_iff_tilde_finite_generatingSections.mp
    (show Module.Finite A (↑(kernel g : ModuleCat A)) from inferInstance)
  let e' : tilde (kernel g) ≅ kernel f := tildeKernelIso g ≪≫
    kernel.mapIso _ _ e (Iso.refl _) (by
      change (tilde.functor A).map g ≫ 𝟙 _ = e.hom ≫ f
      rw [Category.comp_id, hfg])
  let H := SheafOfModules.GeneratingSections.equivOfIso e' G
  exact ⟨H, ⟨hG.finite⟩⟩

end Noetherian

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along an open immersion preserves finite limits. -/
theorem restrictFunctor_preservesFiniteLimits {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] :
    PreservesFiniteLimits (Scheme.Modules.restrictFunctor f) := by
  let α : X.presheaf ⟶ f.opensFunctor.op ⋙ Y.presheaf := { app U := (f.appIso U.unop).inv }
  let φ : X.ringCatSheaf ⟶ (f.opensFunctor.sheafPushforwardContinuous _ _ _).obj Y.ringCatSheaf :=
    ⟨Functor.whiskerRight α (forget₂ CommRingCat RingCat)⟩
  have h : (SheafOfModules.pushforward.{u} φ).IsRightAdjoint := inferInstance
  exact inferInstanceAs (PreservesFiniteLimits (SheafOfModules.pushforward.{u} φ))

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of module sheaves that is an isomorphism on an open cover is an isomorphism. -/
theorem isIso_of_isIso_restrict_of_isOpenCover {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)
    (hU : IsOpenCover U) {F G : X.Modules} (f : F ⟶ G)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).map f)) :
    IsIso f := by
  let a : (⟨F.presheaf, F.isSheaf⟩ : TopCat.Sheaf Ab X) ⟶ ⟨G.presheaf, G.isSheaf⟩ :=
    ⟨(Scheme.Modules.toPresheaf X).map f⟩
  have ha : IsIso a := by
    apply (TopCat.Presheaf.isIso_iff_stalkFunctor_map_iso a).mpr
    intro x
    obtain ⟨i, hi⟩ := hU.exists_mem x
    let y : (U i).toScheme := ⟨x, hi⟩
    let e := Scheme.Modules.restrictStalkNatIso (U i).ι y
    let H := Scheme.Modules.toPresheaf (U i).toScheme ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} y
    have h' : IsIso (H.map ((Scheme.Modules.restrictFunctor (U i).ι).map f)) :=
      (H.mapIso (@asIso _ _ _ _ ((Scheme.Modules.restrictFunctor (U i).ι).map f)
        (h i))).isIso_hom
    exact (NatIso.isIso_map_iff e f).mp h'
  have hf : IsIso ((Scheme.Modules.toPresheaf X).map f) :=
    ((TopCat.Sheaf.forget Ab X).mapIso (@asIso _ _ _ _ a ha)).isIso_hom
  exact isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)

section Coherence

open SheafOfModules Scheme.Modules

/-- The coherence condition for a sheaf of modules: local finite generation,
and local finite generation of the kernel of every map from a finite free
module sheaf on an open subset. -/
@[expose]
def IsCoherent {X : Scheme.{u}} (F : X.Modules) : Prop :=
  F.IsFiniteType ∧
    ∀ (U : X.Opens) (ι : Type u) [Finite ι] (f : free ι ⟶ F.restrict U.ι),
      (kernel f).IsFiniteType

set_option backward.isDefEq.respectTransparency false in
private noncomputable def overGeneratingSections {X : Scheme.{u}} {F : X.Modules}
    (U : X.Opens) (G : (F.restrict U.ι).GeneratingSections) :
    (F.over U).GeneratingSections := by
  let e := overEquiv U
  let v := (overFunctorEquiv U).app F
  let w := (overFunctorEquiv U).app (unit X.ringCatSheaf) ≪≫ restrictUnitIso U.ι
  let _ : PreservesColimitsOfSize.{u, u} e.inverse :=
    e.symm.toAdjunction.leftAdjoint_preservesColimits
  let H := G.map e.inverse (e.unitIso.app _ ≪≫ e.inverse.mapIso w)
  exact H.equivOfIso ((e.inverse.mapIso v.symm) ≪≫ (e.unitIso.app _).symm)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def restrictGeneratingSections {X : Scheme.{u}} {F : X.Modules}
    (U : X.Opens) (G : (F.over U).GeneratingSections) :
    (F.restrict U.ι).GeneratingSections := by
  let e := overEquiv U
  let w := (overFunctorEquiv U).app (unit X.ringCatSheaf) ≪≫ restrictUnitIso U.ι
  let _ : PreservesColimitsOfSize.{u, u} e.functor :=
    e.toAdjunction.leftAdjoint_preservesColimits
  exact (G.map e.functor w.symm).equivOfIso ((overFunctorEquiv U).app F)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isOpenCover_finiteGeneratingSections {X : Scheme.{u}} {F : X.Modules}
    (hF : F.IsFiniteType) :
    ∃ (ι : Type u) (W : ι → X.Opens), IsOpenCover W ∧
      ∀ i, ∃ G : (F.restrict (W i).ι).GeneratingSections, G.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hF.exists_localGeneratorsData
  refine ⟨σ.I, σ.X, (Opens.coversTop_iff X σ.X).mp σ.coversTop, fun i => ?_⟩
  exact ⟨restrictGeneratingSections (σ.X i) (σ.generators i),
    ⟨(hσ.isFiniteType i).finite⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem isQuasicoherent_of_openCover_presentation {X : Scheme.{u}} {F : X.Modules}
    {ι : Type u} (W : ι → X.Opens) (hW : IsOpenCover W)
    (P : ∀ i, (F.restrict (W i).ι).Presentation) : F.IsQuasicoherent := by
  let p (i : ι) : (F.over (W i)).Presentation := by
    let e := overEquiv (W i)
    let v := (overFunctorEquiv (W i)).app F
    let w := (overFunctorEquiv (W i)).app (unit X.ringCatSheaf) ≪≫ restrictUnitIso (W i).ι
    let _ : PreservesColimitsOfSize.{u, u} e.inverse :=
      e.symm.toAdjunction.leftAdjoint_preservesColimits
    exact ((P i).map e.inverse (e.unitIso.app _ ≪≫ e.inverse.mapIso w)).ofIsIso
      (e.inverse.mapIso v.symm ≪≫ (e.unitIso.app _).symm).hom
  have h (i : ι) : (F.over (W i)).IsQuasicoherent := (p i).isQuasicoherent
  exact IsQuasicoherent.of_coversTop F W ((Opens.coversTop_iff X W).mpr hW)

set_option backward.isDefEq.respectTransparency false in
private theorem overGeneratingSections_finite {X : Scheme.{u}} {F : X.Modules}
    (U : X.Opens) (G : (F.restrict U.ι).GeneratingSections) (hG : G.IsFiniteType) :
    (overGeneratingSections U G).IsFiniteType := by
  exact ⟨hG.finite⟩

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem finiteType_of_affineGeneratingSections {X : Scheme.{u}} {F : X.Modules}
    (h : ∀ U : X.affineOpens, ∃ G : (F.restrict U.1.ι).GeneratingSections, G.IsFiniteType) :
    F.IsFiniteType := by
  classical
  choose G hG using h
  let q : LocalGeneratorsData.{u} F :=
    { I := X.affineOpens
      X := Subtype.val
      coversTop := (Opens.coversTop_iff X (fun U : X.affineOpens => (U : X.Opens))).mpr
        (iSup_affineOpens_eq_top X)
      generators := fun U => overGeneratingSections U.1 (G U) }
  constructor
  refine ⟨q, LocalGeneratorsData.IsFiniteType.mk (p := q) ?_⟩
  intro U
  exact overGeneratingSections_finite (q.X U) (G U) (hG U)

set_option backward.isDefEq.respectTransparency false in
/-- Over a locally Noetherian scheme, kernels of maps from finite free sheaves
into quasi-coherent modules are of finite type. -/
theorem kernel_free_isFiniteType {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F : X.Modules} [F.IsQuasicoherent] (ι : Type u) [Finite ι] (f : free ι ⟶ F) :
    (kernel f).IsFiniteType := by
  apply finiteType_of_affineGeneratingSections
  intro U
  let j := U.2.isoSpec.inv ≫ U.1.ι
  let S := Γ(X, (U : X.Opens))
  have hS : IsNoetherianRing S := IsLocallyNoetherian.component_noetherian U
  let P := restrictFunctor j
  let Q := restrictFunctor U.2.isoSpec.hom
  have hPc : PreservesColimitsOfSize.{u, u} P := inferInstance
  have hQ : PreservesColimitsOfSize.{u, u} Q := inferInstance
  have hP : PreservesFiniteLimits P := restrictFunctor_preservesFiniteLimits j
  have hK : PreservesLimit (parallelPair f 0) P := inferInstance
  let M := moduleSpecΓFunctor.obj (P.obj F)
  let v : tilde M ≅ P.obj F := asIso ((P.obj F).fromTildeΓ)
  let w := mapFreeIso P ι (restrictUnitIso j).symm
  let a := w.hom ≫ P.map f ≫ v.inv
  obtain ⟨G, hG⟩ := kernel_free_tilde_finiteGeneratingSections ι a
  let e : kernel a ≅ P.obj (kernel f) :=
    kernel.mapIso _ _ w v (by simp [a]) ≪≫ (PreservesKernel.iso P f).symm
  let H := G.equivOfIso e
  let L := H.map Q (restrictUnitIso U.2.isoSpec.hom).symm
  have hj : U.2.isoSpec.hom ≫ j = U.1.ι := by simp [j]
  let k : Q.obj (P.obj (kernel f)) ≅ (restrictFunctor U.1.ι).obj (kernel f) :=
    (restrictFunctorComp U.2.isoSpec.hom j).symm.app _ ≪≫ (restrictFunctorCongr hj).app _
  exact ⟨L.equivOfIso k, ⟨hG.finite⟩⟩

/-- Finite type and quasi-coherence imply coherence on a locally Noetherian scheme. -/
theorem isCoherent_of_isFiniteType_of_isQuasicoherent {X : Scheme.{u}} [IsLocallyNoetherian X]
    {F : X.Modules} (hF : F.IsFiniteType) [F.IsQuasicoherent] :
    IsCoherent F := by
  refine ⟨hF, ?_⟩
  intro U ι _ f
  exact kernel_free_isFiniteType ι f

set_option backward.isDefEq.respectTransparency false in
private noncomputable def presentationOnKernelGeneratingOpen {X : Scheme.{u}} {F : X.Modules}
    (G : F.GeneratingSections) (V : X.Opens)
    (H : ((restrictFunctor V.ι).obj (kernel G.π)).GeneratingSections) :
    (F.restrict V.ι).Presentation := by
  let P := restrictFunctor V.ι
  have hP : PreservesColimitsOfSize.{u, u} P := inferInstance
  have hk : PreservesFiniteLimits P := restrictFunctor_preservesFiniteLimits V.ι
  have hk' : PreservesLimit (parallelPair G.π 0) P := inferInstance
  let η := (restrictUnitIso V.ι).symm
  let G' := G.map P η
  let e : kernel G'.π ≅ P.obj (kernel G.π) :=
    kernel.mapIso _ _ (mapFreeIso P G.I η) (Iso.refl _) (by
      change G'.π ≫ 𝟙 (P.obj F) = _
      rw [Category.comp_id]
      exact G.map_π_eq P η) ≪≫ (PreservesKernel.iso P G.π).symm
  exact ⟨G', H.equivOfIso e.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- A coherent sheaf of modules is quasi-coherent. -/
theorem IsCoherent.isQuasicoherent {X : Scheme.{u}} {F : X.Modules} (hF : IsCoherent F) :
    F.IsQuasicoherent := by
  classical
  obtain ⟨ι, U, hU, hG⟩ := exists_isOpenCover_finiteGeneratingSections hF.1
  choose G hG using hG
  have hK (i : ι) : (kernel (G i).π).IsFiniteType := by
    have : Finite (G i).I := (hG i).finite
    exact hF.2 (U i) (G i).I (G i).π
  choose κ V hV H hH using fun i => exists_isOpenCover_finiteGeneratingSections (hK i)
  let W (i : Σ j, κ j) := (U i.1).ι ''ᵁ V i.1 i.2
  have hW : IsOpenCover W := by
    change iSup W = ⊤
    apply top_unique
    intro x _
    rw [Opens.mem_iSup]
    obtain ⟨i, hi⟩ := hU.exists_mem x
    obtain ⟨j, hj⟩ := (hV i).exists_mem (⟨x, hi⟩ : (U i).toScheme)
    exact ⟨⟨i, j⟩, ⟨⟨x, hi⟩, hj, rfl⟩⟩
  apply isQuasicoherent_of_openCover_presentation W hW
  intro i
  let j := (V i.1 i.2).ι ≫ (U i.1).ι
  let e := IsOpenImmersion.isoOfRangeEq j (W i).ι (by
    change Set.range ((U i.1).ι ∘ (V i.1 i.2).ι) = Set.range (W i).ι
    rw [Scheme.Opens.range_ι, Set.range_comp, Scheme.Opens.range_ι]
    rfl)
  let p := presentationOnKernelGeneratingOpen (G i.1) (V i.1 i.2) (H i.1 i.2)
  have hj : e.inv ≫ j = (W i).ι := IsOpenImmersion.isoOfRangeEq_inv_fac _ _ _
  let q := p.ofIsIso ((restrictFunctorComp _ _).app F).inv
  exact (presentationRestrict e.inv q).ofIsIso
    ((restrictFunctorComp e.inv j).app F).inv |>.ofIsIso ((restrictFunctorCongr hj).app F).hom

/-- EGA I.1.5.2, the structure sheaf of a Noetherian affine spectrum is coherent. -/
theorem structureSheaf_isCoherent [IsNoetherianRing A] :
    IsCoherent (unit (Spec A).ringCatSheaf) := by
  have h := structureSheaf_isFinitePresentation (A := A)
  exact isCoherent_of_isFiniteType_of_isQuasicoherent inferInstance

end Coherence

end ProjectSinthome.EGAI.CoherentModules
