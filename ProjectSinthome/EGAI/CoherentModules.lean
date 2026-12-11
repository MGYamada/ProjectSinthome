module

public import ProjectSinthome.EGAI.AssociatedSheaf.Exact
public import Mathlib.Algebra.Module.FinitePresentation

/-! Finite presentations of associated sheaves in EGA I (1960), §1.5. -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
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

/-- The associated sheaf of a finite module over a Noetherian ring is locally finitely presented. -/
theorem tilde_isFinitePresentation [IsNoetherianRing A] [Module.Finite A M] :
    (tilde M).IsFinitePresentation := by
  obtain ⟨P, hP⟩ := exists_finite_presentation_tilde (M := M)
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

end ProjectSinthome.EGAI.CoherentModules
