module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! EGA I (1960), §1.7, on affine schemes and morphisms of their underlying ringed spaces. -/

public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

namespace ProjectSinthome.EGAI.AffineMorphisms

universe u

/-- EGA I.1.7.1, the characterization of affineness on the underlying ringed space. -/
theorem isAffine_iff_ringedSpaceIsoSpec (X : Scheme.{u}) :
    IsAffine X ↔ ∃ A : CommRingCat.{u},
      Nonempty (X.toLocallyRingedSpace.toSheafedSpace ≅
        (Spec A).toLocallyRingedSpace.toSheafedSpace) := by
  constructor
  · intro h
    exact ⟨Γ(X, ⊤), ⟨(Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).mapIso X.isoSpec⟩⟩
  · rintro ⟨A, ⟨e⟩⟩
    let e' : X ≅ Spec A := Scheme.fullyFaithfulForgetToLocallyRingedSpace.preimageIso
      (LocallyRingedSpace.isoOfSheafedSpaceIso e)
    exact essImage_Spec.mp ⟨Opposite.op A, ⟨e'.symm⟩⟩

/-- EGA I.1.7.4, the Hom equivalence with the ring map given by global sections. -/
noncomputable def affineHomEquiv (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y] :
    (X ⟶ Y) ≃ (Γ(Y, ⊤) ⟶ Γ(X, ⊤)) where
  toFun f := f.appTop
  invFun φ := X.isoSpec.hom ≫ Spec.map φ ≫ Y.isoSpec.inv
  left_inv f := by simp [Scheme.isoSpec_hom_naturality_assoc]
  right_inv φ := by
    apply Spec.map_injective
    rw [← cancel_mono Y.isoSpec.inv, Scheme.isoSpec_inv_naturality]
    simp

/-- EGA I.1.7.3, the locality criterion for a raw morphism of ringed spaces. -/
theorem rawAffineHom_is_canonical_iff_stalkMaps_local
    (X Y : Scheme.{u}) [IsAffine X] [IsAffine Y]
    (f : X.toLocallyRingedSpace.toPresheafedSpace.Hom
      Y.toLocallyRingedSpace.toPresheafedSpace) :
    (∃ φ : Γ(Y, ⊤) ⟶ Γ(X, ⊤),
      f = ((affineHomEquiv X Y).symm φ).toLRSHom.toHom) ↔
      ∀ x, IsLocalHom (f.stalkMap x).hom := by
  constructor
  · rintro ⟨φ, rfl⟩ x
    infer_instance
  · intro hf
    let g : X ⟶ Y := ⟨⟨f, hf⟩⟩
    exact ⟨g.appTop, congrArg (fun k : X ⟶ Y => k.toLRSHom.toHom)
      ((affineHomEquiv X Y).left_inv g).symm⟩

/-- EGA I.1.7.5, the monomorphism in the category of ringed spaces. -/
theorem mono_ringedSpaceMap_spec_of_surjective {A B : CommRingCat.{u}}
    (φ : A ⟶ B) (hφ : Function.Surjective φ) :
    Mono ((Scheme.forgetToLocallyRingedSpace ⋙
      LocallyRingedSpace.forgetToSheafedSpace).map (Spec.map φ)) := by
  have : IsClosedImmersion (Spec.map φ) := IsClosedImmersion.spec_of_surjective φ hφ
  apply SheafedSpace.mono_of_base_injective_of_stalk_epi
  · exact (Spec.map φ).isEmbedding.injective
  · intro x
    exact ConcreteCategory.epi_of_surjective _ ((Spec.map φ).stalkMap_surjective x)

end ProjectSinthome.EGAI.AffineMorphisms
