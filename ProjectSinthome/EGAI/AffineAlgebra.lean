module

public import ProjectSinthome.EGAI.QuasicoherentFunctoriality
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Adjoin.Basic

/-! Associated algebra sheaves and modules in EGA I.1.3.13 and I.1.6.3. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

open ProjectSinthome.EGAI.AssociatedSheaf

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The sheaf of rings associated to an affine algebra. -/
noncomputable abbrev affineAlgebraSheaf : TopCat.Sheaf RingCat.{u} (Spec R) :=
  ((Opens.map (Spec.map φ).base).sheafPushforwardContinuous _ _ _).obj (Spec S).ringCatSheaf

/-- The structure map of the affine algebra sheaf. -/
@[expose]
noncomputable def affineAlgebraSheafHom : (Spec R).ringCatSheaf ⟶ affineAlgebraSheaf φ :=
  (Spec.map φ).toRingCatSheafHom

/-- The associated sheaf of an S-module, retaining its action by the affine
algebra sheaf before restricting to the structure sheaf. -/
@[expose]
noncomputable def affineAlgebraModuleFunctor :
    ModuleCat S ⥤ SheafOfModules.{u} (affineAlgebraSheaf φ) :=
  tilde.functor S ⋙ SheafOfModules.pushforward
    (F := Opens.map (Spec.map φ).base) (𝟙 (affineAlgebraSheaf φ))

/-- Forgetting the affine algebra action yields the associated sheaf of the original
module with restricted scalars. -/
noncomputable def affineAlgebraModuleRestrictScalarsIso :
    affineAlgebraModuleFunctor φ ⋙ SheafOfModules.restrictScalars (affineAlgebraSheafHom φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R :=
  (show affineAlgebraModuleFunctor φ ⋙ SheafOfModules.restrictScalars (affineAlgebraSheafHom φ) ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) from Iso.refl _) ≪≫
    (tildeRestrictScalarsIso φ).symm

/-- The sections of the affine algebra sheaf on D(f) are the localization of S
at the image of f. -/
noncomputable def affineAlgebraBasicOpenIso (f : R) :
    Localization.Away (φ f) ≃+* (affineAlgebraSheaf φ).obj.obj
      (op (PrimeSpectrum.basicOpen f)) := by
  let e := (Spec S).presheaf.mapIso (eqToIso (SpecMap_preimage_basicOpen φ f)).op
  exact (structureSheafBasicOpenIso (R := S) (φ f)).toRingEquiv.trans
    e.commRingCatIsoToRingEquiv

section Adjoin

open scoped Pointwise

variable {R S A B : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
variable [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B]

/-- Extension of scalars along a localization commutes with adjoining a submodule. -/
theorem localized_adjoin (W : Submonoid R) [IsLocalization W S]
    [IsScalarTower R S B] (f : A →ₐ[R] B) [IsLocalizedModule W f.toLinearMap]
    (P : Submodule R A) :
    (Algebra.adjoin R (P : Set A)).toSubmodule.localized' S W f.toLinearMap =
      (Algebra.adjoin S (P.localized' S W f.toLinearMap : Set B)).toSubmodule := by
  let C := Algebra.adjoin R (P : Set A)
  let D := Algebra.adjoin S (P.localized' S W f.toLinearMap : Set B)
  let Q := Submodule.span S (f '' (C : Set A))
  change C.toSubmodule.localized' S W f.toLinearMap = D.toSubmodule
  rw [Submodule.localized'_eq_span]
  change Q = D.toSubmodule
  have h₁ : (1 : B) ∈ Q := Submodule.subset_span ⟨1, C.one_mem, map_one f⟩
  have hmul : ∀ x ∈ Q, ∀ y ∈ Q, x * y ∈ Q := by
    apply Submodule.mul_le.mp
    change Submodule.span S (f '' (C : Set A)) *
        Submodule.span S (f '' (C : Set A)) ≤ Q
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a * b, C.mul_mem ha hb, map_mul f a b⟩
  let E := Q.toSubalgebra h₁ (fun x y hx hy => hmul x hx y hy)
  refine le_antisymm ?_ ?_
  · have hCD : C ≤ (D.restrictScalars R).comap f := by
      apply Algebra.adjoin_le
      intro x hx
      exact Algebra.subset_adjoin (s := (P.localized' S W f.toLinearMap : Set B))
        ⟨x, hx, 1, by simp⟩
    exact Submodule.span_le.mpr (by rintro _ ⟨x, hx, rfl⟩; exact hCD hx)
  · have hDE : D ≤ E := by
      apply Algebra.adjoin_le
      change (P.localized' S W f.toLinearMap : Set B) ⊆ Q
      rw [Submodule.localized'_eq_span]
      exact Submodule.span_mono (Set.image_mono Algebra.subset_adjoin)
    exact hDE

end Adjoin

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
