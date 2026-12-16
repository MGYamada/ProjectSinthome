module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-! EGA I (1960), I.3.2.6. Products over a base scheme and their open restrictions. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

namespace ProjectSinthome.EGAI.FibreProducts

universe u v w

variable {S X Y Z : Scheme.{u}} {p : Z ⟶ X} {q : Z ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}

/-- I.3.2.6.1. The two restrictions on the intersection of inverse images are
the projections of a product over the original base. -/
theorem isPullback_restrict (h : IsPullback p q f g) (U : X.Opens) (V : Y.Opens) :
    IsPullback (p.resLE U (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_left)
      (q.resLE V (p ⁻¹ᵁ U ⊓ q ⁻¹ᵁ V) inf_le_right) (U.ι ≫ f) (V.ι ≫ g) := by
  exact ((isPullback_opens_inf (p ⁻¹ᵁ U) (q ⁻¹ᵁ V)).paste_horiz
    (isPullback_morphismRestrict p U)).paste_vert
      ((isPullback_morphismRestrict q V).flip.paste_horiz h)

/-- Test the square over an open cover of the first factor. The preimages may be
presented by any pullback squares, in particular by actual open subschemes. -/
private theorem isPullback_of_cover_left {ι : Type v} {U : ι → X.Opens}
    (hU : IsOpenCover U)
    (h : ∀ i, ∃ (W : Scheme.{u}) (r : W ⟶ Z) (s : W ⟶ (U i).toScheme),
      IsPullback r s p (U i).ι ∧ IsPullback s (r ≫ q) ((U i).ι ≫ f) g) :
    IsPullback p q f g := by
  apply Scheme.isPullback_of_openCover p q f g (X.openCoverOfIsOpenCover U hU)
  intro i
  obtain ⟨W, r, s, hr, hs⟩ := h i
  change IsPullback (pullback.snd p (U i).ι) (pullback.fst p (U i).ι ≫ q) ((U i).ι ≫ f) g
  exact hs.of_iso hr.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

/-- I.3.2.6.2. Products can be tested on pairs of opens from two arbitrary covers. -/
theorem isPullback_of_openCovers {ι : Type v} {κ : Type w}
    {U : ι → X.Opens} {V : κ → Y.Opens} (hU : IsOpenCover U) (hV : IsOpenCover V)
    (h : ∀ i j, IsPullback (p.resLE (U i) (p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ V j) inf_le_left)
      (q.resLE (V j) (p ⁻¹ᵁ U i ⊓ q ⁻¹ᵁ V j) inf_le_right)
      ((U i).ι ≫ f) ((V j).ι ≫ g)) :
    IsPullback p q f g := by
  refine isPullback_of_cover_left hU fun i =>
    ⟨_, _, _, (isPullback_morphismRestrict p (U i)).flip, ?_⟩
  apply IsPullback.flip
  refine isPullback_of_cover_left hV fun j => ?_
  -- Pulling V back to the first preimage gives the intersection in the hypothesis.
  have square := (isPullback_opens_inf (p ⁻¹ᵁ U i) (q ⁻¹ᵁ V j)).paste_vert
    (isPullback_morphismRestrict q (V j)).flip
  exact ⟨_, _, _, square, (h i j).flip⟩

/-- I.3.2.6. The product exists for any two schemes over S. We exhibit both
the pullback square and the bijection on S-morphisms of I.3.2.1. -/
theorem exists_product (A B : Over S) :
    ∃ (P : Over S) (a : P ⟶ A) (b : P ⟶ B),
      IsPullback a.left b.left A.hom B.hom ∧
      ∀ T : Over S, Function.Bijective (fun k : T ⟶ P => (k ≫ a, k ≫ b)) := by
  refine ⟨A ⨯ B, prod.fst, prod.snd,
    Over.isPullback_of_binaryFan_isLimit _ (limit.isLimit (pair A B)), ?_⟩
  intro T
  constructor
  · intro k l h
    exact prod.hom_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rintro ⟨a, b⟩
    exact ⟨prod.lift a b, Prod.ext (prod.lift_fst a b) (prod.lift_snd a b)⟩

end ProjectSinthome.EGAI.FibreProducts
