module

public import Mathlib.CategoryTheory.Comma.Over.Pullback

public section

open CategoryTheory CategoryTheory.Limits

universe u v w w'

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {C : Type u} {D : Type v} [Category.{w} C] [Category.{w'} D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {X : C} {Y : D} (σ : X ⟶ G.obj Y)


private noncomputable def underAdjunctionHomEquivAux (P : Under X) (Q : Under Y) :
    ((Under.post F).obj P ⟶ (Under.map ((adj.homEquiv X Y).symm σ)).obj Q) ≃
      (P ⟶ (Under.map σ).obj ((Under.post G).obj Q)) where
  toFun f := Under.homMk ((adj.homEquiv P.right Q.right) f.right) <| by
    let f' : F.obj P.right ⟶ Q.right := f.right
    have h : F.map P.hom ≫ f' = (adj.homEquiv X Y).symm σ ≫ Q.hom := Under.w f
    change P.hom ≫ (adj.homEquiv P.right Q.right) f' = σ ≫ G.map Q.hom
    simpa only [Equiv.apply_symm_apply] using
      (adj.homEquiv_naturality_left_square P.hom f' ((adj.homEquiv X Y).symm σ) Q.hom h)
  invFun g := Under.homMk ((adj.homEquiv P.right Q.right).symm g.right) <| by
    have h := Under.w g
    change P.hom ≫ g.right = σ ≫ G.map Q.hom at h
    change F.map P.hom ≫ (adj.homEquiv P.right Q.right).symm g.right =
      (adj.homEquiv X Y).symm σ ≫ Q.hom
    exact adj.homEquiv_naturality_right_square _ _ _ _ h
  left_inv f := by
    apply Under.UnderMorphism.ext
    exact (adj.homEquiv P.right Q.right).symm_apply_apply _
  right_inv f := by
    apply Under.UnderMorphism.ext
    exact (adj.homEquiv P.right Q.right).apply_symm_apply _

variable [HasPushouts D]


/-! Inverse image for objects under a fixed base. -/

/-- The inverse-image construction on algebras over fixed objects: apply the
left adjoint to the algebra and push out along the comparison of base objects. -/
noncomputable abbrev algebraPullback (P : Under X) : Under Y :=
  (Under.pushout ((adj.homEquiv X Y).symm σ)).obj ((Under.post F).obj P)

/-- The universal property of inverse image for objects under a fixed base. -/
noncomputable def algebraPullbackHomEquiv (P : Under X) (Q : Under Y) :
    (algebraPullback adj σ P ⟶ Q) ≃
      (P ⟶ (Under.map σ).obj ((Under.post G).obj Q)) :=
  ((Under.mapPushoutAdj ((adj.homEquiv X Y).symm σ)).homEquiv _ _).trans
    (underAdjunctionHomEquivAux adj σ P Q)

theorem algebraPullbackHomEquiv_naturality {P : Under X} {Q Q' : Under Y}
    (f : algebraPullback adj σ P ⟶ Q) (g : Q ⟶ Q') :
    algebraPullbackHomEquiv adj σ P Q' (f ≫ g) =
      algebraPullbackHomEquiv adj σ P Q f ≫
        (Under.map σ).map ((Under.post G).map g) := by
  let J := Under.mapPushoutAdj ((adj.homEquiv X Y).symm σ)
  change underAdjunctionHomEquivAux adj σ P Q' (J.homEquiv _ _ (f ≫ g)) =
    underAdjunctionHomEquivAux adj σ P Q (J.homEquiv _ _ f) ≫
      (Under.map σ).map ((Under.post G).map g)
  rw [J.homEquiv_naturality_right]
  let f' : F.obj P.right ⟶ Q.right := (J.homEquiv _ _ f).right
  apply Under.UnderMorphism.ext
  change (adj.homEquiv P.right Q'.right) (f' ≫ g.right) =
    (adj.homEquiv P.right Q.right) f' ≫ G.map g.right
  exact adj.homEquiv_naturality_right f' g.right

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
