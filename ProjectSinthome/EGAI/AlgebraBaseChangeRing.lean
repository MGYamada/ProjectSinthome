module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.CategoryTheory.Comma.Over.Pullback

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

open scoped TensorProduct

variable {R S B : CommRingCat.{u}} (a : R ⟶ S) (φ : R ⟶ B)

/-- The affine algebra obtained by extension of scalars along a ring map. -/
noncomputable abbrev affineBaseChangedAlgebra : CommRingCat.{u} :=
  letI := a.hom.toAlgebra
  letI := φ.hom.toAlgebra
  CommRingCat.of (S ⊗[R] B)

noncomputable abbrev affineBaseChangedAlgebraCocone : PushoutCocone a φ :=
  letI := a.hom.toAlgebra
  letI := φ.hom.toAlgebra
  CommRingCat.pushoutCocone R S B

noncomputable abbrev affineBaseChangedAlgebraHom : S ⟶ affineBaseChangedAlgebra a φ :=
  (affineBaseChangedAlgebraCocone a φ).inl

noncomputable abbrev affineBaseChangedAlgebraIncl : B ⟶ affineBaseChangedAlgebra a φ :=
  (affineBaseChangedAlgebraCocone a φ).inr

noncomputable abbrev affineBaseChangedAlgebraIsColimit :
    IsColimit (affineBaseChangedAlgebraCocone a φ) :=
  letI := a.hom.toAlgebra
  letI := φ.hom.toAlgebra
  CommRingCat.pushoutCoconeIsColimit R S B

set_option backward.isDefEq.respectTransparency false in
/-- The universal property of extending a commutative algebra's scalars. -/
noncomputable def affineBaseChangedAlgebraHomEquiv (Q : Under S) :
    (Under.mk φ ⟶ (Under.map a).obj Q) ≃
      (Under.mk (affineBaseChangedAlgebraHom a φ) ⟶ Q) where
  toFun h := by
    have w : a ≫ Q.hom = φ ≫ h.right := (Under.w h).symm
    let c := affineBaseChangedAlgebraIsColimit a φ
    exact Under.homMk (c.desc (PushoutCocone.mk Q.hom h.right w))
      (show (affineBaseChangedAlgebraCocone a φ).inl ≫
          c.desc (PushoutCocone.mk Q.hom h.right w) = Q.hom from
        PushoutCocone.IsColimit.inl_desc c Q.hom h.right w)
  invFun h := Under.homMk (affineBaseChangedAlgebraIncl a φ ≫ h.right) (by
    change φ ≫ (affineBaseChangedAlgebraCocone a φ).inr ≫ h.right = a ≫ Q.hom
    rw [← Category.assoc, ← (affineBaseChangedAlgebraCocone a φ).condition, Category.assoc]
    exact congrArg (a ≫ ·) (Under.w h))
  left_inv h := by
    apply Under.UnderMorphism.ext
    have w : a ≫ Q.hom = φ ≫ h.right := (Under.w h).symm
    exact PushoutCocone.IsColimit.inr_desc (affineBaseChangedAlgebraIsColimit a φ) Q.hom h.right w
  right_inv h := by
    let c := affineBaseChangedAlgebraIsColimit a φ
    let k := affineBaseChangedAlgebraIncl a φ ≫ h.right
    have w : a ≫ Q.hom = φ ≫ k := by
      change a ≫ Q.hom = φ ≫ (affineBaseChangedAlgebraCocone a φ).inr ≫ h.right
      rw [← Category.assoc φ, ← (affineBaseChangedAlgebraCocone a φ).condition, Category.assoc]
      exact congrArg (a ≫ ·) (Under.w h).symm
    apply Under.UnderMorphism.ext
    change c.desc (PushoutCocone.mk Q.hom k w) = h.right
    apply PushoutCocone.IsColimit.hom_ext c
    · exact (PushoutCocone.IsColimit.inl_desc c Q.hom k w).trans (Under.w h).symm
    · exact PushoutCocone.IsColimit.inr_desc c Q.hom k w

set_option backward.isDefEq.respectTransparency false in
theorem affineBaseChangedAlgebraHomEquiv_naturality {Q Q' : Under S}
    (h : Under.mk φ ⟶ (Under.map a).obj Q) (g : Q ⟶ Q') :
    affineBaseChangedAlgebraHomEquiv a φ Q' (h ≫ (Under.map a).map g) =
      affineBaseChangedAlgebraHomEquiv a φ Q h ≫ g := by
  let c := affineBaseChangedAlgebraIsColimit a φ
  let l := affineBaseChangedAlgebraHomEquiv a φ Q h
  let l' := affineBaseChangedAlgebraHomEquiv a φ Q' (h ≫ (Under.map a).map g)
  have hl : (affineBaseChangedAlgebraCocone a φ).inr ≫ l.right = h.right :=
    PushoutCocone.IsColimit.inr_desc c Q.hom h.right (Under.w h).symm
  have hl' : (affineBaseChangedAlgebraCocone a φ).inr ≫ l'.right = h.right ≫ g.right :=
    PushoutCocone.IsColimit.inr_desc c Q'.hom (h.right ≫ g.right)
      (Under.w (h ≫ (Under.map a).map g)).symm
  change l' = l ≫ g
  apply Under.UnderMorphism.ext
  change l'.right = l.right ≫ g.right
  apply PushoutCocone.IsColimit.hom_ext c
  · rw [← Category.assoc]
    exact (Under.w l').trans ((Under.w g).symm.trans
      (congrArg (· ≫ g.right) (Under.w l).symm))
  · rw [← Category.assoc, hl]
    exact hl'

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
