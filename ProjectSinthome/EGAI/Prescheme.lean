module

public import Mathlib.AlgebraicGeometry.FunctionField
public import ProjectSinthome.EGAI.AffineMorphisms

/-! EGA I (1960), I.2.1. A préschéma is a mathlib scheme, without a separation hypothesis. -/

public section

open AlgebraicGeometry TopologicalSpace CategoryTheory
open scoped AlgebraicGeometry

namespace ProjectSinthome.EGAI.Prescheme

universe u

variable {X : Scheme.{u}}

/-- I.2.1.1. Test affineness on the restricted ringed space, as in I.1.7.1. -/
theorem isAffineOpen_iff_ringedSpaceIsoSpec (U : X.Opens) :
    IsAffineOpen U ↔ ∃ A : CommRingCat.{u},
      Nonempty (U.toScheme.toLocallyRingedSpace.toSheafedSpace ≅
        (Spec A).toLocallyRingedSpace.toSheafedSpace) :=
  AffineMorphisms.isAffine_iff_ringedSpaceIsoSpec U.toScheme

/-- I.2.1.2. Each point admits an affine open neighbourhood. -/
theorem exists_affine_neighbourhood (x : X) :
    ∃ W : X.Opens, IsAffineOpen W ∧ x ∈ W :=
  ⟨(X.affineCover.f (X.affineCover.idx x)).opensRange,
    isAffineOpen_opensRange _, X.affineCover.covers x⟩

/-- I.2.1.3, refinement step. We may use any affine neighbourhood of the point. -/
theorem exists_affine_basicOpen_subset {x : X} {W V : X.Opens}
    (hW : IsAffineOpen W) (hxW : x ∈ W) (hxV : x ∈ V) :
    ∃ f : Γ(X, W), IsAffineOpen (X.basicOpen f) ∧ x ∈ X.basicOpen f ∧
      X.basicOpen f ≤ V ⊓ W := by
  obtain ⟨f, hle, hx⟩ := hW.exists_basicOpen_le (V := V ⊓ W) ⟨x, hxV, hxW⟩ hxW
  exact ⟨f, hW.basicOpen f, hx, hle⟩

/-- I.2.1.3. The affine opens form a basis for the topology. -/
theorem affineOpens_isBasis (X : Scheme.{u}) : Opens.IsBasis X.affineOpens := by
  rw [Opens.isBasis_iff_nbhd]
  intro V x hxV
  obtain ⟨W, hW, hxW⟩ := exists_affine_neighbourhood (X := X) x
  obtain ⟨f, hf, hx, hle⟩ := exists_affine_basicOpen_subset hW hxW hxV
  exact ⟨X.basicOpen f, hf, hx, hle.trans inf_le_left⟩

/-- I.2.1.4. The underlying space is Kolmogorov. -/
theorem underlying_t0 (X : Scheme.{u}) : T0Space X := inferInstance

/-- I.2.1.5. Each irreducible closed subset has exactly one generic point. -/
theorem existsUnique_genericPoint {Y : Set X} (hY : IsClosed Y) (hi : IsIrreducible Y) :
    ∃! x : X, IsGenericPoint x Y := by
  obtain ⟨x, hx⟩ := QuasiSober.sober hi hY
  exact ⟨x, hx, fun _ hy => hy.eq hx⟩

/-- I.2.1.5. The inverse of the point-closure map takes the generic point. -/
noncomputable def pointClosureEquiv (X : Scheme.{u}) : X ≃ IrreducibleCloseds X :=
  irreducibleSetEquivPoints.symm.toEquiv

@[simp]
theorem pointClosureEquiv_apply (x : X) :
    (pointClosureEquiv X x : Set X) = closure {x} := by
  exact coe_irreducibleEquivPoints_symm_apply x

theorem isGenericPoint_pointClosureEquiv_symm (Y : IrreducibleCloseds X) :
    IsGenericPoint ((pointClosureEquiv X).symm Y) (Y : Set X) := by
  rw [isGenericPoint_def, ← pointClosureEquiv_apply, Equiv.apply_symm_apply]

/-- I.2.1.6. The local ring of X along an irreducible closed subset Y. -/
noncomputable abbrev localRingAlong (Y : IrreducibleCloseds X) : CommRingCat.{u} :=
  X.presheaf.stalk ((pointClosureEquiv X).symm Y)

/-- The stalk does not depend on how the generic point was supplied. -/
theorem localRingAlong_eq_stalk (Y : IrreducibleCloseds X) {y : X}
    (hy : IsGenericPoint y (Y : Set X)) :
    localRingAlong (X := X) Y = X.presheaf.stalk y := by
  unfold localRingAlong
  rw [(isGenericPoint_pointClosureEquiv_symm (X := X) Y).eq hy]

/-- I.2.1.6. For an irreducible scheme the ring of rational functions is this stalk.
No reducedness or field structure is assumed. -/
theorem localRingAlong_univ (X : Scheme.{u}) [IrreducibleSpace X] :
    localRingAlong (X := X)
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ X, isClosed_univ⟩ = X.functionField :=
  localRingAlong_eq_stalk _ (genericPoint_spec X)

/-- I.2.1.7. The scheme on U has precisely the restriction of the original ringed space. -/
theorem openSubscheme_ringedSpace (U : X.Opens) :
    U.toScheme.toLocallyRingedSpace.toSheafedSpace =
      X.toLocallyRingedSpace.toSheafedSpace.restrict U.isOpenEmbedding := rfl

/-- I.2.1.8. Integrality in terms of the underlying space and the structure sheaf. -/
theorem integral_iff (X : Scheme.{u}) :
    IsIntegral X ↔ IrreducibleSpace X ∧ IsReduced X :=
  isIntegral_iff_irreducibleSpace_and_isReduced X

/-- I.2.1.8. Every point has an integral open neighbourhood. -/
def LocallyIntegral (X : Scheme.{u}) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsIntegral U.toScheme

/-- The neighbourhoods in I.2.1.8 can be chosen affine by I.2.1.3. -/
theorem locallyIntegral_iff_affine (X : Scheme.{u}) :
    LocallyIntegral X ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧
      IsIntegral U.toScheme := by
  constructor
  · intro h x
    obtain ⟨V, hx, hV⟩ := h x
    obtain ⟨U, hU, hxU, hUV⟩ := Opens.isBasis_iff_nbhd.mp (affineOpens_isBasis X) hx
    have : Nonempty (Scheme.Opens.toScheme (X := X) U) := ⟨⟨x, hxU⟩⟩
    exact ⟨U, hxU, hU, isIntegral_of_isOpenImmersion (X.homOfLE hUV)⟩
  · intro h x
    obtain ⟨U, hx, _, hU⟩ := h x
    exact ⟨U, hx, hU⟩

end ProjectSinthome.EGAI.Prescheme
