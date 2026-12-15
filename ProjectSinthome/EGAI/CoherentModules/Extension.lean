module

public import ProjectSinthome.EGAI.CoherentModules
public import ProjectSinthome.EGAI.QuasicoherentOpen
public import ProjectSinthome.EGAI.AssociatedSheaf.Stalks
public import ProjectSinthome.EGAI.AssociatedSheaf.Restriction
public import Mathlib.RingTheory.Localization.Finiteness

/-! Extension of finite-type and coherent modules in EGA I.1.5.1–3. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open SheafOfModules Scheme.Modules

universe u

namespace ProjectSinthome.EGAI.CoherentModules

open ProjectSinthome.EGAI.AssociatedSheaf
open ProjectSinthome.EGAI.QuasicoherentOpen

variable {R : CommRingCat.{u}} (V : (Spec R).Opens)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def sectionsFromTop {X : Scheme.{u}} (M : X.Modules) (t : Γ(M, ⊤)) :
    M.sections :=
  M.val.sectionsMk (fun U => M.val.map U.unop.leTop.op t) (by
    intro U W a
    exact (PresheafOfModules.map_comp_apply M.val U.unop.leTop.op a t).symm)

private theorem sectionsTop_injective {X : Scheme.{u}} {M : X.Modules} :
    Function.Injective (fun s : M.sections => s.val (op ⊤)) := by
  intro s t h
  apply PresheafOfModules.sections_ext
  intro U
  rw [← s.2 U.unop.leTop.op, ← t.2 U.unop.leTop.op]
  exact congrArg (M.val.map U.unop.leTop.op) h

private theorem sectionsFromTop_eval {X : Scheme.{u}} {M : X.Modules} (t : Γ(M, ⊤)) :
    (sectionsFromTop M t).val (op ⊤) = t := by
  change M.presheaf.map (𝟙 (op ⊤)) t = t
  rw [M.presheaf.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem epi_of_lift {X : Scheme.{u}} {F G : X.Modules} (g : G.GeneratingSections)
    (a : F ⟶ G) (l : g.I → F.sections) (h : ∀ i, sectionsMap a (l i) = g.s i) : Epi a := by
  let b : free g.I ⟶ F := F.freeHomEquiv.symm l
  have hb : b ≫ a = g.π := by
    apply G.freeHomEquiv.injective
    rw [show b = F.freeHomEquiv.symm l from rfl, freeHomEquiv_symm_comp]
    funext i
    simp [h i]
  have : Epi (b ≫ a) := by rw [hb]; exact g.epi
  exact epi_of_epi b a

local notation "D" => PrimeSpectrum.basicOpen

set_option backward.isDefEq.respectTransparency false in
private theorem image_basic (g : R) (hg : D g ≤ V) :
    V.ι ''ᵁ ((V.ι ⁻¹ᵁ D g).ι ''ᵁ ⊤) = D g := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι,
    Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
  exact inf_eq_right.mpr hg

set_option backward.isDefEq.respectTransparency false in
private noncomputable def restrictedBasicSections (g : R) (hg : D g ≤ V)
    (F : (Spec R).Modules) :
    Γ((F.restrict V.ι).restrict (V.ι ⁻¹ᵁ D g).ι, ⊤) ≅ Γ(F, D g) :=
  (F.restrict V.ι).restrictAppIso _ _ ≪≫ F.restrictAppIso _ _ ≪≫
    F.presheaf.mapIso (eqToIso (image_basic V g hg).symm).op

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedBasicSections_natural (g : R) (hg : D g ≤ V)
    {F H : (Spec R).Modules} (a : F ⟶ H)
    (t : Γ((F.restrict V.ι).restrict (V.ι ⁻¹ᵁ D g).ι, ⊤)) :
    (restrictedBasicSections V g hg H).hom
        (((restrictFunctor (V.ι ⁻¹ᵁ D g).ι).map ((restrictFunctor V.ι).map a)).val.app
          (op ⊤) t) =
      a.val.app (op (D g)) ((restrictedBasicSections V g hg F).hom t) := by
  exact congrArg (fun k : F.presheaf.obj _ ⟶ H.presheaf.obj _ => k t)
    (((toPresheaf (Spec R)).map a).naturality
      (eqToHom (image_basic V g hg).symm).op).symm

set_option backward.isDefEq.respectTransparency false in
/-- The finitely many numerators of the chosen basic-open generators span a
submodule whose associated sheaf restricts isomorphically to the given open. -/
theorem exists_finite_restrict_tilde_of_basic_generators
    (M : ModuleCat R) {I : Type u} [Finite I] (g : I → R) (hg : ∀ i, D (g i) ≤ V)
    (hcover : IsOpenCover (fun i => V.ι ⁻¹ᵁ D (g i)))
    (G : ∀ i, (((tilde M).restrict V.ι).restrict (V.ι ⁻¹ᵁ D (g i)).ι).GeneratingSections)
    (hG : ∀ i, (G i).IsFiniteType) :
    ∃ P : Submodule R M, P.FG ∧
      IsIso ((restrictFunctor V.ι).map (tilde.map (ModuleCat.ofHom P.subtype))) := by
  classical
  let z (i : I) (j : (G i).I) : LocalizedModule.Away (g i) M :=
    (basicOpenSectionsIso M (g i)).symm
      ((restrictedBasicSections V (g i) (hg i) (tilde M)).hom ((G i).s j |>.val (op ⊤)))
  have hnum (i : I) (j : (G i).I) :
      ∃ m : M, ∃ d : Submonoid.powers (g i), LocalizedModule.mk m d = z i j := by
    obtain ⟨⟨m, d⟩, hd⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers (g i))
      (LocalizedModule.mkLinearMap (Submonoid.powers (g i)) M) (z i j)
    exact ⟨m, d, (IsLocalizedModule.mk_eq_mk' ..).trans hd⟩
  choose m d hmd using hnum
  let P := Submodule.span R (Set.range (fun j : (i : I) × (G i).I => m j.1 j.2))
  have hfin (i : I) : Finite (G i).I := (hG i).finite
  have hP : P.FG := Submodule.fg_span (Set.finite_range _)
  refine ⟨P, hP, ?_⟩
  let L := ModuleCat.of R P
  let a : L ⟶ M := ModuleCat.ofHom P.subtype
  let b := (restrictFunctor V.ι).map (tilde.map a)
  apply isIso_of_isIso_restrict_of_isOpenCover _ hcover b
  intro i
  let Pj := (V.ι ⁻¹ᵁ D (g i)).ι
  let F₁ := ((tilde L).restrict V.ι).restrict Pj
  let F₂ := ((tilde M).restrict V.ι).restrict Pj
  let c : F₁ ⟶ F₂ := (restrictFunctor Pj).map b
  have h1 : PreservesFiniteLimits (restrictFunctor V.ι) := restrictFunctor_preservesFiniteLimits V.ι
  have h2 : PreservesFiniteLimits (restrictFunctor Pj) := restrictFunctor_preservesFiniteLimits Pj
  have ha : Mono a := (ModuleCat.mono_iff_injective _).mpr P.subtype_injective
  have htilde : Mono (tilde.map a) := (tilde.functor R).map_mono a
  have hb : Mono b := (restrictFunctor V.ι).map_mono (tilde.map a)
  have hc : Mono c := (restrictFunctor Pj).map_mono b
  have hepi : Epi c := by
    apply epi_of_lift (G i) c (fun j => sectionsFromTop F₁
      ((restrictedBasicSections V (g i) (hg i) (tilde L)).inv
        (basicOpenSectionsIso L (g i)
          (LocalizedModule.mk (⟨m i j, Submodule.subset_span ⟨⟨i, j⟩, rfl⟩⟩ : P) (d i j)))))
    intro j
    apply sectionsTop_injective
    change c.val.app (op ⊤) _ = ((G i).s j).val (op ⊤)
    rw [sectionsFromTop_eval]
    have hi := (ConcreteCategory.bijective_of_isIso
      (restrictedBasicSections V (g i) (hg i) (tilde M)).hom).1
    apply hi
    rw [restrictedBasicSections_natural V (g i) (hg i) (tilde.map a)]
    rw [Iso.inv_hom_id_apply]
    rw [basicOpenSectionsIso_natural]
    rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk', ← IsLocalizedModule.mk_eq_mk']
    change basicOpenSectionsIso M (g i) (LocalizedModule.mk (m i j) (d i j)) = _
    rw [hmd]
    exact (basicOpenSectionsIso M (g i)).apply_symm_apply _
  exact isIso_of_mono_of_epi c

/-- A compact basic-open cover can be refined by a finite basic-open family
subordinate to a given open cover. -/
theorem exists_finite_basic_refinement
    {I : Type u} (W : Opens (PrimeSpectrum R)) (hV : IsCompact (W : Set (PrimeSpectrum R)))
    (U : I → Opens (PrimeSpectrum R))
    (hcover : W ≤ ⨆ i, U i) :
    ∃ s : Finset (Σ i : I, {g : R // PrimeSpectrum.basicOpen g ≤ U i}),
      W ≤ s.sup (fun w => PrimeSpectrum.basicOpen w.2.1) := by
  let J := Σ i : I, {g : R // PrimeSpectrum.basicOpen g ≤ U i}
  have hle : W ≤ ⨆ w : J, PrimeSpectrum.basicOpen w.2.1 := by
    rw [IsConcreteLE.le_iff]
    intro x hx
    have hxcover : x ∈ (⨆ i, U i : Opens (PrimeSpectrum R)) :=
      (IsConcreteLE.le_iff.mp hcover) hx
    obtain ⟨i, hxi⟩ := TopologicalSpace.Opens.mem_iSup.mp hxcover
    obtain ⟨B, hB, hxB, hBU⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxi (U i).2
    rcases hB with ⟨B', hBin, hEq⟩
    obtain ⟨g, hg⟩ := Set.mem_range.mp hBin
    have hSub : (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) ⊆ (U i : Set (PrimeSpectrum R)) := by
      rw [hg, hEq]
      exact hBU
    have hgi : PrimeSpectrum.basicOpen g ≤ U i := IsConcreteLE.le_iff.mpr hSub
    have hxg : x ∈ (PrimeSpectrum.basicOpen g : Set (PrimeSpectrum R)) := by
      rw [hg, hEq]
      exact hxB
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, ⟨g, hgi⟩⟩, hxg⟩
  have hVcompact : IsCompactElement W := (Opens.isCompactElement_iff W).2 hV
  obtain ⟨s, hs⟩ :=
    (isCompactElement_iff_exists_le_iSup_of_le_iSup W).mp hVcompact J
      (fun w => PrimeSpectrum.basicOpen w.2.1) hle
  exact ⟨s, hs⟩


set_option backward.isDefEq.respectTransparency false in
private noncomputable def restrictChartGenerators {X : Scheme.{u}} (F : X.Modules)
    (σ : F.LocalGeneratorsData) (i : σ.I) (U : X.Opens) (h : U ≤ σ.X i) : (F.restrict U.ι).GeneratingSections := by
  let f : U ⟶ σ.X i := homOfLE h
  let G₁ := (σ.generators i).map (SheafOfModules.overMap X.ringCatSheaf f)
    (SheafOfModules.overMapUnitIso (R := X.ringCatSheaf) (f := f))
  let η : SheafOfModules.unit U.toScheme.ringCatSheaf ≅
      (Scheme.Modules.overEquiv U).functor.obj (SheafOfModules.unit (X.ringCatSheaf.over U)) :=
    ((Scheme.Modules.overFunctorEquiv U).app (SheafOfModules.unit X.ringCatSheaf) ≪≫
      Scheme.Modules.restrictUnitIso U.ι).symm
  let _ : PreservesColimitsOfSize.{u, u} (overEquiv U).functor :=
    (overEquiv U).toAdjunction.leftAdjoint_preservesColimits
  let G₂ := G₁.map (Scheme.Modules.overEquiv U).functor η
  exact G₂.equivOfIso ((Scheme.Modules.overFunctorEquiv U).app F)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_finite_basic_generators (hV : IsCompact (V : Set (Spec R)))
    (F : V.toScheme.Modules) (hF : F.IsFiniteType) :
    ∃ (I : Type u) (_ : Finite I) (g : I → R), (∀ i, D (g i) ≤ V) ∧
      IsOpenCover (fun i => V.ι ⁻¹ᵁ D (g i)) ∧
      ∀ i, ∃ G : (F.restrict (V.ι ⁻¹ᵁ D (g i)).ι).GeneratingSections, G.IsFiniteType := by
  obtain ⟨σ, hσ⟩ := hF.exists_localGeneratorsData
  let U (i : σ.I) := V.ι ''ᵁ σ.X i
  have hU : IsOpenCover σ.X := (Opens.coversTop_iff V.toScheme σ.X).mp σ.coversTop
  have hcover : V ≤ iSup U := by
    intro x hx
    obtain ⟨i, hi⟩ := hU.exists_mem (⟨x, hx⟩ : V.toScheme)
    exact Opens.mem_iSup.mpr ⟨i, ⟨⟨x, hx⟩, hi, rfl⟩⟩
  obtain ⟨s, hs⟩ := exists_finite_basic_refinement V hV U hcover
  let g (i : s) : R := i.val.2.1
  have hg (i : s) : D (g i) ≤ V := by
    refine i.val.2.2.trans ?_
    simpa only [Scheme.Opens.opensRange_ι] using V.ι.image_le_opensRange (σ.X i.val.1)
  have h₁ : IsOpenCover (fun i : s => V.ι ⁻¹ᵁ D (g i)) := by
    apply top_unique
    intro x _
    have hx : x.val ∈ s.sup (fun i => D i.2.1) := hs x.property
    rw [Finset.sup_eq_iSup, Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    rw [Opens.mem_iSup] at hi ⊢
    obtain ⟨his, hx⟩ := hi
    exact ⟨⟨i, his⟩, hx⟩
  refine ⟨s, inferInstance, g, hg, h₁, fun i => ?_⟩
  have hi : V.ι ⁻¹ᵁ D (g i) ≤ σ.X i.val.1 := by
    have h := V.ι.preimage_mono i.val.2.2
    rwa [Scheme.Hom.preimage_image_eq] at h
  exact ⟨restrictChartGenerators F σ i.val.1 _ hi, ⟨(hσ.isFiniteType i.val.1).finite⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- A finite-type quasi-coherent module on a quasi-compact open of an affine
spectrum extends as the associated sheaf of a finite module. -/
theorem exists_finite_restrict_tilde (hV : IsCompact (V : Set (Spec R)))
    (F : V.toScheme.Modules) (hF : F.IsFiniteType) [F.IsQuasicoherent] :
    ∃ M : ModuleCat R, Module.Finite R M ∧ Nonempty ((tilde M).restrict V.ι ≅ F) := by
  classical
  obtain ⟨I, hI, g, hg, hcover, G⟩ := exists_finite_basic_generators V hV F hF
  choose G hG using G
  obtain ⟨N, ⟨e⟩⟩ := exists_restrict_tilde V hV F
  let H i := (G i).equivOfIso ((restrictFunctor (V.ι ⁻¹ᵁ D (g i)).ι).mapIso e.symm)
  obtain ⟨P, hP, h⟩ := exists_finite_restrict_tilde_of_basic_generators V N g hg hcover H
    (fun i => ⟨(hG i).finite⟩)
  let a := (restrictFunctor V.ι).map (tilde.map (ModuleCat.ofHom P.subtype))
  exact ⟨ModuleCat.of R P, Module.Finite.of_fg hP, ⟨(@asIso _ _ _ _ a h) ≪≫ e⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.5.1 in the order of the original three conditions. -/
theorem coherentOpen_tfae [IsNoetherianRing R] (F : V.toScheme.Modules) :
    List.TFAE [IsCoherent F, F.IsFiniteType ∧ F.IsQuasicoherent,
      ∃ M : ModuleCat R, Module.Finite R M ∧ Nonempty ((tilde M).restrict V.ι ≅ F)] := by
  tfae_have 1 → 2 := fun h => ⟨h.1, h.isQuasicoherent⟩
  tfae_have 2 → 3
  | ⟨hF, hQ⟩ => exists_finite_restrict_tilde V (NoetherianSpace.isCompact _) F hF
  tfae_have 3 → 1
  | ⟨M, hM, ⟨e⟩⟩ => by
    have hp := restrict_tilde_isFinitePresentation (M := M) V.ι
    have h := (SheafOfModules.isFinitePresentation V.toScheme.ringCatSheaf).prop_of_iso e hp
    exact isCoherent_of_isFiniteType_of_isQuasicoherent inferInstance
  tfae_finish

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.5.3, a coherent sheaf on an open subset of a Noetherian affine
spectrum is the restriction of a coherent sheaf on the whole spectrum. -/
theorem exists_coherent_extension [IsNoetherianRing R] (F : V.toScheme.Modules)
    (hF : IsCoherent F) :
    ∃ G : (Spec R).Modules, IsCoherent G ∧ Nonempty (G.restrict V.ι ≅ F) := by
  obtain ⟨M, hM, he⟩ := (coherentOpen_tfae V F).out 1 3 |>.mp hF
  let G : (Spec R).Modules := tilde M
  have hp : G.IsFinitePresentation := tilde_isFinitePresentation (M := M)
  have ht : G.IsFiniteType := inferInstance
  exact ⟨G, isCoherent_of_isFiniteType_of_isQuasicoherent ht, he⟩

set_option backward.isDefEq.respectTransparency false in
/-- If an associated sheaf is of finite type on an affine spectrum, its
underlying module is finite. -/
theorem moduleFinite_of_tilde_isFiniteType {M : ModuleCat R} (hM : (tilde M).IsFiniteType) :
    Module.Finite R M := by
  obtain ⟨σ, hσ⟩ := hM.exists_localGeneratorsData
  let t : Set R := {f | ∃ i, D f ≤ σ.X i}
  have hcover : IsOpenCover σ.X := (Opens.coversTop_iff (Spec R) σ.X).mp σ.coversTop
  have ht : Ideal.span t = ⊤ := by
    apply PrimeSpectrum.iSup_basicOpen_eq_top_iff'.mp
    apply top_unique
    intro x _
    obtain ⟨i, hi⟩ := hcover.exists_mem x
    obtain ⟨W, ⟨_, ⟨f, rfl⟩, rfl⟩, hf, hfi⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hi (σ.X i).2
    exact Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨⟨i, hfi⟩, hf⟩⟩
  apply Module.Finite.of_localizationSpan t ht
  rintro ⟨f, hf⟩
  obtain ⟨i, hi⟩ := hf
  let G := restrictChartGenerators (tilde M) σ i (D f) hi
  let j := (basicOpenIsoSpecAway f).inv
  let W : (Spec R).Opens := D f
  have hj : j ≫ W.ι = Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))) := by
    simp [j, W, basicOpenIsoSpecAway]
  let P := restrictFunctor j
  have hP : PreservesColimitsOfSize.{u, u} P := inferInstance
  let H := G.map P (restrictUnitIso j).symm
  let e := ((restrictFunctorComp j W.ι).app (tilde M)).symm ≪≫
    (restrictFunctorCongr hj).app (tilde M) ≪≫ restrictTildeAwayIso f M
  exact moduleFinite_of_tilde_generatingSections (H.equivOfIso e) ⟨(hσ.isFiniteType i).finite⟩

end ProjectSinthome.EGAI.CoherentModules
