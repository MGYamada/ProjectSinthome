module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Topology.LocalAtTarget
public import ProjectSinthome.EGAI.Prescheme

/-! EGA I (1960), I.2.2. Morphisms of preschemes. -/

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped AlgebraicGeometry

namespace ProjectSinthome.EGAI.PreschemeMorphisms

universe u

variable {X Y Z : Scheme.{u}}

/-- I.2.2.1. A ringed-space morphism underlies a scheme morphism exactly when
the induced homomorphisms of stalks are local. -/
theorem isSchemeHom_iff_local
    (a : X.toLocallyRingedSpace.toPresheafedSpace.Hom
      Y.toLocallyRingedSpace.toPresheafedSpace) :
    (∃ f : X ⟶ Y, f.toLRSHom.toHom = a) ↔ ∀ x, IsLocalHom (a.stalkMap x).hom := by
  constructor
  · rintro ⟨f, rfl⟩ x
    exact f.prop x
  · intro h
    exact ⟨⟨⟨a, h⟩⟩, rfl⟩

/-- I.2.2.1. Passing to the residue fields gives an embedding in the same
direction as the stalk map, compatible with the quotient maps. -/
theorem residueField_embedding (f : X ⟶ Y) (x : X) :
    Function.Injective (f.residueFieldMap x) ∧
      Y.residue (f x) ≫ f.residueFieldMap x = f.stalkMap x ≫ X.residue x :=
  ⟨(f.residueFieldMap x).hom.injective, Scheme.residue_residueFieldMap f x⟩

/-- I.2.2.2. The maps on local rings compose contravariantly. -/
theorem comp_stalkMap (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).stalkMap x = g.stalkMap (f x) ≫ f.stalkMap x :=
  Scheme.Hom.stalkMap_comp f g x

/-- I.2.2.3. An open inclusion is monic even as a morphism of ringed spaces. -/
theorem openInclusion_mono (U : X.Opens) :
    Mono ((Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).map U.ι) ∧ Mono U.ι := by
  refine ⟨?_, inferInstance⟩
  apply SheafedSpace.mono_of_base_injective_of_stalk_epi
  · exact U.ι.isOpenEmbedding.injective
  · intro x
    change Epi (U.ι.stalkMap x)
    rw [← U.stalkIso_inv x]
    exact IsIso.epi_of_iso (U.stalkIso x).inv

/-- I.2.2.4 for an explicit coordinate ring A. -/
noncomputable def specTargetEquiv (X : Scheme.{u}) (A : CommRingCat.{u}) :
    (X ⟶ Spec A) ≃ (A ⟶ Γ(X, ⊤)) where
  toFun f := (Scheme.ΓSpecIso A).inv ≫ f.appTop
  invFun φ := (ΓSpec.adjunction.homEquiv X (op A)) φ.op
  left_inv f := by
    apply ext_of_isAffine
    rw [ΓSpec_adjunction_homEquiv_eq, Iso.hom_inv_id_assoc]
  right_inv φ := ΓSpecIso_inv_ΓSpec_adjunction_homEquiv φ

/-- I.2.2.4. Only the target is required to be affine. -/
noncomputable def affineTargetEquiv (X S : Scheme.{u}) [IsAffine S] :
    (X ⟶ S) ≃ (Γ(S, ⊤) ⟶ Γ(X, ⊤)) :=
  (Iso.homCongr (Iso.refl X) S.isoSpec).trans (specTargetEquiv X _)

@[simp]
theorem affineTargetEquiv_apply [IsAffine Y] (f : X ⟶ Y) :
    affineTargetEquiv X Y f = f.appTop := by
  change (Scheme.ΓSpecIso _).inv ≫ (𝟙 X ≫ f ≫ Y.toSpecΓ).appTop = _
  rw [Category.id_comp, Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop,
    Iso.inv_hom_id_assoc]

/-- I.2.2.4.1. The inverse image of D(a) is the nonvanishing locus of φ(a). -/
theorem preimage_basicOpen {A : CommRingCat.{u}} (φ : A ⟶ Γ(X, ⊤)) (a : A) :
    (specTargetEquiv X A).symm φ ⁻¹ᵁ PrimeSpectrum.basicOpen a = X.basicOpen (φ a) := by
  rw [← basicOpen_eq_of_affine, Scheme.preimage_basicOpen_top]
  exact congrArg (fun ψ : A ⟶ Γ(X, ⊤) => X.basicOpen (ψ a))
    ((specTargetEquiv X A).apply_symm_apply φ)

/-- I.2.2.5 and 0.4.4.1. An f-morphism is a map F → f_*G. Its map on sections
is linear over A via the homomorphism corresponding to f in I.2.2.4.
Only F has to be quasi-coherent for this argument. -/
noncomputable def moduleHomEquiv {A : CommRingCat.{u}} (f : X ⟶ Spec A)
    (F : (Spec A).Modules) [F.IsQuasicoherent] (G : X.Modules) :
    (F ⟶ (Scheme.Modules.pushforward f).obj G) ≃
      (moduleSpecΓFunctor.obj F ⟶
        (ModuleCat.restrictScalars (specTargetEquiv X A f).hom).obj (G.val.obj (op ⊤))) :=
  (Iso.homCongr (asIso F.fromTildeΓ).symm (Iso.refl _)).trans
    (tilde.adjunction.homEquiv (moduleSpecΓFunctor.obj F) ((Scheme.Modules.pushforward f).obj G))

section Composition

variable {f : X ⟶ Y} {g : Y ⟶ Z}

/-- I.2.2.7(i), open maps. -/
theorem open_comp (hf : IsOpenMap f) (hg : IsOpenMap g) : IsOpenMap (f ≫ g) :=
  hg.comp hf

/-- I.2.2.7(i), closed maps. -/
theorem closed_comp (hf : IsClosedMap f) (hg : IsClosedMap g) : IsClosedMap (f ≫ g) :=
  hg.comp hf

/-- I.2.2.7(i), dominant morphisms. -/
theorem dominant_comp (hf : DenseRange f) (hg : DenseRange g) : DenseRange (f ≫ g) :=
  hg.comp hf g.continuous

/-- I.2.2.7(i), surjections. -/
theorem surjective_comp (hf : Function.Surjective f) (hg : Function.Surjective g) :
    Function.Surjective (f ≫ g) :=
  hg.comp hf

/-- I.2.2.7(ii). Closedness descends along a surjection on the source. -/
theorem closed_of_surjective_comp (hf : Function.Surjective f) (h : IsClosedMap (f ≫ g)) :
    IsClosedMap g :=
  IsClosedMap.of_comp_surjective hf f.continuous h

/-- I.2.2.7(iii). A surjective composite has a surjective second factor. -/
theorem surjective_of_comp (h : Function.Surjective (f ≫ g)) : Function.Surjective g :=
  Function.Surjective.of_comp (g := f) h

end Composition

section OpenCover

variable (f : X ⟶ Y) {ι : Type*} {U : ι → Y.Opens} (hU : IsOpenCover U)

include hU

/-- I.2.2.8. Openness is local on the target. -/
theorem open_iff_restrict : IsOpenMap f ↔ ∀ i, IsOpenMap (f ∣_ U i) := by
  simp_rw [morphismRestrict_base]
  exact hU.isOpenMap_iff_restrictPreimage

/-- I.2.2.8. Closedness is local on the target. -/
theorem closed_iff_restrict : IsClosedMap f ↔ ∀ i, IsClosedMap (f ∣_ U i) := by
  simp_rw [morphismRestrict_base]
  exact hU.isClosedMap_iff_restrictPreimage

/-- I.2.2.8. Surjectivity is local on the target. -/
theorem surjective_iff_restrict :
    Function.Surjective f ↔ ∀ i, Function.Surjective (f ∣_ U i) := by
  simp_rw [morphismRestrict_base]
  exact Set.surjective_iff_surjective_of_iUnion_eq_univ hU.iSup_set_eq_univ

/-- I.2.2.8. Dominance is local on the target. -/
theorem dominant_iff_restrict : DenseRange f ↔ ∀ i, DenseRange (f ∣_ U i) := by
  simp_rw [morphismRestrict_base]
  exact hU.denseRange_iff_restrictPreimage

end OpenCover

end ProjectSinthome.EGAI.PreschemeMorphisms
