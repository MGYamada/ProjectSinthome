module

public import ProjectSinthome.EGAI.QuasicoherentAlgebra
public import ProjectSinthome.EGAI.QuasicoherentFunctoriality
public import ProjectSinthome.EGAI.AlgebraPullbackUnder
public import ProjectSinthome.EGAI.AlgebraBaseChangeRing
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Ring.Colimits

/-! Inverse image of an associated affine algebra sheaf. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

local instance (X : TopCat.{u}) : HasPushouts (TopCat.Sheaf CommRingCat.{u} X) :=
  inferInstanceAs (HasPushouts (Sheaf (Opens.grothendieckTopology X) CommRingCat.{u}))

variable {R S B : CommRingCat.{u}} (a : R ⟶ S) (φ : R ⟶ B)

set_option quotPrecheck false in
local notation "G" => (TopCat.Sheaf.pushforward CommRingCat (Spec.map a).base)
local notation "δ" => (affineCommAlgebraSheafHom a)
local notation "A" => (Under.mk (affineCommAlgebraSheafHom φ))
local notation "T" => (Under.mk (affineCommAlgebraSheafHom (affineBaseChangedAlgebraHom a φ)))
set_option quotPrecheck false in
local notation "Adj" => (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat (Spec.map a).base)

/-- Pullback of the associated algebra sheaf, over the target structure sheaf. -/
noncomputable abbrev affineAlgebraPullback : Under (Spec S).sheaf :=
  algebraPullback Adj δ A

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraPullback_globalAlgebraMap (Q : Under (Spec S).sheaf) :
    globalAlgebraMap ((G).obj Q.right) (δ ≫ (G).map Q.hom) =
      a ≫ globalAlgebraMap Q.right Q.hom := by
  change (Scheme.ΓSpecIso R).inv ≫ (Spec.map a).appTop ≫ Q.hom.hom.app (op ⊤) =
    a ≫ (Scheme.ΓSpecIso S).inv ≫ Q.hom.hom.app (op ⊤)
  rw [← Category.assoc, ← Category.assoc, Scheme.ΓSpecIso_inv_naturality]

private noncomputable def affineAlgebraPullback_globalHomEquiv
    (Q : Under (Spec S).sheaf) :
    (Under.mk φ ⟶ Under.mk
      (globalAlgebraMap ((G).obj Q.right) (δ ≫ (G).map Q.hom))) ≃
      (Under.mk φ ⟶ (Under.map a).obj (Under.mk (globalAlgebraMap Q.right Q.hom))) where
  toFun f := Under.homMk f.right ((Under.w f).trans (affineAlgebraPullback_globalAlgebraMap a Q))
  invFun f := Under.homMk f.right ((Under.w f).trans (affineAlgebraPullback_globalAlgebraMap a Q).symm)
  left_inv _ := Under.UnderMorphism.ext rfl
  right_inv _ := Under.UnderMorphism.ext rfl

private noncomputable def affineAlgebraPullbackGlobalHom (Q : Under (Spec S).sheaf) :
    (A ⟶ (Under.map δ).obj ((Under.post G).obj Q)) ≃
      (Under.mk φ ⟶ (Under.map a).obj (Under.mk (globalAlgebraMap Q.right Q.hom))) :=
  (affineAlgebraHomEquiv φ ((G).obj Q.right) (δ ≫ (G).map Q.hom)).trans
    (affineAlgebraPullback_globalHomEquiv a (φ := φ) Q)

private noncomputable def affineAlgebraPullbackHomEquiv (Q : Under (Spec S).sheaf) :
    (affineAlgebraPullback a φ ⟶ Q) ≃ (T ⟶ Q) :=
  (algebraPullbackHomEquiv Adj δ A Q).trans <|
    (affineAlgebraPullbackGlobalHom a φ Q).trans <|
      (affineBaseChangedAlgebraHomEquiv a φ (Under.mk (globalAlgebraMap Q.right Q.hom))).trans
        (affineAlgebraHomEquiv (affineBaseChangedAlgebraHom a φ) Q.right Q.hom).symm

set_option backward.isDefEq.respectTransparency false in
private theorem affineAlgebraPullbackHomEquiv_naturality {Q Q' : Under (Spec S).sheaf}
    (f : affineAlgebraPullback a φ ⟶ Q) (g : Q ⟶ Q') :
    affineAlgebraPullbackHomEquiv a φ Q' (f ≫ g) =
      affineAlgebraPullbackHomEquiv a φ Q f ≫ g := by
  let post : (Under.mk (globalAlgebraMap Q.right Q.hom)) ⟶
      (Under.mk (globalAlgebraMap Q'.right Q'.hom)) :=
    Under.homMk (g.right.hom.app (op ⊤)) (by
      change ((Scheme.ΓSpecIso S).inv ≫ Q.hom.hom.app (op ⊤)) ≫ g.right.hom.app (op ⊤) =
        (Scheme.ΓSpecIso S).inv ≫ Q'.hom.hom.app (op ⊤)
      rw [Category.assoc]
      exact congrArg ((Scheme.ΓSpecIso S).inv ≫ ·)
        (congrArg (fun j : (Spec S).sheaf ⟶ Q'.right => j.hom.app (op ⊤)) (Under.w g)))
  let f' := algebraPullbackHomEquiv Adj δ A Q f
  let g' := (Under.map δ).map ((Under.post G).map g)
  have hg : affineAlgebraPullbackGlobalHom a φ Q' (f' ≫ g') =
      affineAlgebraPullbackGlobalHom a φ Q f' ≫ (Under.map a).map post := by
    apply Under.UnderMorphism.ext
    exact affineAlgebraHomEquiv_naturality_right φ ((G).obj Q.right) (δ ≫ (G).map Q.hom) f' g'
  let e (U : Under (Spec S).sheaf) := affineAlgebraHomEquiv
    (affineBaseChangedAlgebraHom a φ) U.right U.hom
  apply (e Q').injective
  change (e Q') ((e Q').symm
    (affineBaseChangedAlgebraHomEquiv a φ _ (affineAlgebraPullbackGlobalHom a φ Q'
      (algebraPullbackHomEquiv Adj δ A Q' (f ≫ g))))) =
    (e Q') (affineAlgebraPullbackHomEquiv a φ Q f ≫ g)
  rw [Equiv.apply_symm_apply, algebraPullbackHomEquiv_naturality, hg,
    affineBaseChangedAlgebraHomEquiv_naturality]
  apply Under.UnderMorphism.ext
  rw [affineAlgebraHomEquiv_naturality_right]
  change (_ ≫ post).right = ((e Q) (affineAlgebraPullbackHomEquiv a φ Q f)).right ≫ post.right
  rw [show (e Q) (affineAlgebraPullbackHomEquiv a φ Q f) =
    affineBaseChangedAlgebraHomEquiv a φ _ (affineAlgebraPullbackGlobalHom a φ Q f') from
    (e Q).apply_symm_apply _]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.5. The inverse image of the algebra sheaf associated to B is
associated to the scalar extension S ⊗[R] B, over the structure sheaf of Spec S. -/
noncomputable def affineAlgebraPullbackIso :
    affineAlgebraPullback a φ ≅ T := by
  let E := affineAlgebraPullbackHomEquiv a φ
  let back := E _ (𝟙 (affineAlgebraPullback a φ))
  let forw := (E _).symm (𝟙 T)
  have hforw : E _ forw = 𝟙 T := (E _).apply_symm_apply _
  refine ⟨forw, back, (E _).injective ?_, ?_⟩
  · rw [affineAlgebraPullbackHomEquiv_naturality, hforw, Category.id_comp]
  · exact (affineAlgebraPullbackHomEquiv_naturality a φ (𝟙 _) forw).symm.trans
      (by rw [Category.id_comp]; exact hforw)

section Quotient

open scoped TensorProduct

variable (I : Ideal R)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.9. Inverse image of the affine quotient as an algebra over the
structure sheaf is the algebra sheaf of the quotient by the extended ideal. -/
noncomputable def affineAlgebraPullbackQuotientIso :
    affineAlgebraPullback a (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≅
      Under.mk (affineCommAlgebraSheafHom
        (CommRingCat.ofHom (Ideal.Quotient.mk (I.map a.hom)))) := by
  letI := a.hom.toAlgebra
  let q : R ⟶ CommRingCat.of (R ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let e := (affineQuotientBaseChange (S := (S : Type u)) I).symm
  let j : affineBaseChangedAlgebra a q ≅ CommRingCat.of (S ⧸ I.map a.hom) :=
    { hom := CommRingCat.ofHom e.toRingHom
      inv := CommRingCat.ofHom e.symm.toRingHom
      hom_inv_id := CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply)
      inv_hom_id := CommRingCat.hom_ext (RingHom.ext e.apply_symm_apply) }
  have hj : affineBaseChangedAlgebraHom a q ≫ j.hom =
      CommRingCat.ofHom (Ideal.Quotient.mk (I.map a.hom)) := by
    apply CommRingCat.hom_ext
    ext s
    change e (s ⊗ₜ[R] (1 : R ⧸ I)) = Ideal.Quotient.mk (I.map a.hom) s
    exact affineQuotientBaseChange_symm_tmul_one I s
  exact affineAlgebraPullbackIso a q ≪≫ associatedAlgebraSheafIso
    (affineBaseChangedAlgebraHom a q) (CommRingCat.ofHom (Ideal.Quotient.mk (I.map a.hom))) j hj

end Quotient

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
