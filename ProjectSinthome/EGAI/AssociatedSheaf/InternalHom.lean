module

public import ProjectSinthome.EGAI.AssociatedSheaf.HomRestriction
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology

/-! The affine internal Hom sheaf from the principal-open basis. -/

public section

set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : CommRingCat.{u}} (M N : ModuleCat.{u} R)
  [Module.FinitePresentation (R : Type u) M]

local notation "J" => Opens.grothendieckTopology (Spec R)
/-- The principal-open family with the ambient affine spectrum made explicit. -/
abbrev principalOpenFamily (R : CommRingCat.{u}) : R → (Spec R).Opens :=
  PrimeSpectrum.basicOpen

local notation "D" => principalOpenFamily R
local notation "B" => inducedFunctor D
local notation "H" => (ModuleCat.of R (M →ₗ[R] N))

/-- The type-valued sheaf underlying the associated sheaf of the module of maps. -/
@[expose]
noncomputable def associatedHomTypeSheaf : TopCat.Sheaf (Type u) (Spec R) :=
  (sheafCompose J (CategoryTheory.forget (ModuleCat.{u} R))).obj
    (modulesSpecToSheaf.obj (tilde H))

/-- The underlying type-valued associated Hom sheaf on the principal-open basis. -/
noncomputable abbrev associatedHomOnBasicOpens :
    (InducedCategory _ D)ᵒᵖ ⥤ Type u :=
  (B).op ⋙ (associatedHomTypeSheaf M N).obj

/-- The presheaf of morphisms of restricted associated module sheaves on the
principal-open basis. Its transition maps agree with actual restriction. -/
@[expose]
noncomputable def internalHomOnBasicOpens :
    (InducedCategory _ D)ᵒᵖ ⥤ Type u where
  obj f := ((Scheme.Modules.restrictFunctor (basicOpenMap f.unop)).obj (tilde M) ⟶
    (Scheme.Modules.restrictFunctor (basicOpenMap f.unop)).obj (tilde N))
  map {f g} i := ↾fun x => basicOpenTildeHomSectionsEquiv M N g.unop
    ((associatedHomOnBasicOpens M N).map i ((basicOpenTildeHomSectionsEquiv M N f.unop).symm x))
  map_id f := by
    apply ConcreteCategory.hom_ext
    intro x
    change basicOpenTildeHomSectionsEquiv M N f.unop
      ((associatedHomOnBasicOpens M N).map (𝟙 f) ((basicOpenTildeHomSectionsEquiv M N f.unop).symm x)) = x
    rw [(associatedHomOnBasicOpens M N).map_id]
    exact Equiv.apply_symm_apply _ _
  map_comp {f g k} i j := by
    apply ConcreteCategory.hom_ext
    intro x
    let e (f : (InducedCategory _ D)ᵒᵖ) := basicOpenTildeHomSectionsEquiv M N f.unop
    let F := associatedHomOnBasicOpens M N
    change e k (F.map (i ≫ j) ((e f).symm x)) =
      e k (F.map j ((e g).symm (e g (F.map i ((e f).symm x)))))
    have hcomp := congrArg
      (fun m : F.obj f ⟶ F.obj k => e k (m ((e f).symm x))) (F.map_comp i j)
    exact hcomp.trans (congrArg (fun y => e k (F.map j y))
      ((e g).symm_apply_apply (F.map i ((e f).symm x))).symm)

/-- Restriction of the associated Hom sheaf to the basis identifies with the
presheaf of morphisms between the restricted module sheaves. -/
noncomputable def associatedHomBasisIso :
    (B).op ⋙ (associatedHomTypeSheaf M N).obj ≅ internalHomOnBasicOpens M N :=
  NatIso.ofComponents
    (fun f =>
      let e : (associatedHomOnBasicOpens M N).obj f ≃ (internalHomOnBasicOpens M N).obj f :=
        basicOpenTildeHomSectionsEquiv M N f.unop
      e.toIso)
    (by
      intro f g i
      apply ConcreteCategory.hom_ext
      intro s
      change basicOpenTildeHomSectionsEquiv M N g.unop ((associatedHomOnBasicOpens M N).map i s) =
        basicOpenTildeHomSectionsEquiv M N g.unop
          ((associatedHomOnBasicOpens M N).map i ((basicOpenTildeHomSectionsEquiv M N f.unop).symm
            (basicOpenTildeHomSectionsEquiv M N f.unop s)))
      let e := basicOpenTildeHomSectionsEquiv M N f.unop
      exact congrArg (fun y => basicOpenTildeHomSectionsEquiv M N g.unop
        ((associatedHomOnBasicOpens M N).map i y)) ((e.symm_apply_apply s).symm))

set_option backward.isDefEq.respectTransparency false in
/-- The basis presheaf uses the genuine restriction of sheaf maps. -/
theorem internalHomOnBasicOpens_map {f g : (InducedCategory _ D)ᵒᵖ} (i : f ⟶ g)
    (x : (internalHomOnBasicOpens M N).obj f) :
    (internalHomOnBasicOpens M N).map i x =
      basicOpenHomRestrictionMap M N (leOfHom i.unop.hom) x := by
  let hle : principalOpenFamily R g.unop ≤ principalOpenFamily R f.unop :=
    leOfHom i.unop.hom
  let e := basicOpenTildeHomSectionsEquiv M N f.unop
  have h := basicOpenTildeHomSectionsEquiv_naturality M N hle (e.symm x)
  exact h.symm.trans (congrArg (basicOpenHomRestrictionMap M N hle) (e.apply_symm_apply x))

local instance : (B).IsCoverDense J :=
  TopCat.Opens.coverDense_inducedFunctor PrimeSpectrum.isBasis_basic_opens

/-- Morphisms of restricted associated sheaves form a sheaf on the
principal-open site. -/
noncomputable def internalHomBasisSheaf :
    Sheaf ((B).inducedTopology J) (Type u) :=
  ⟨internalHomOnBasicOpens M N, (Presheaf.isSheaf_of_iso_iff (associatedHomBasisIso M N)).mp
    ((B).op_comp_isSheaf ((B).inducedTopology J) J (associatedHomTypeSheaf M N))⟩

/-- The internal Hom sheaf obtained by extending the actual morphism sheaf on
the principal-open basis. -/
noncomputable def internalHomSheaf : TopCat.Sheaf (Type u) (Spec R) :=
  (Functor.sheafInducedTopologyEquivOfIsCoverDense (B) J (Type u)).functor.obj
    (internalHomBasisSheaf M N)

/-- EGA I.1.3.12(ii). The internal Hom arising from actual restrictions is
canonically the underlying sheaf of the module of maps. -/
noncomputable def internalHomSheafIso :
    internalHomSheaf M N ≅ associatedHomTypeSheaf M N := by
  let E := Functor.sheafInducedTopologyEquivOfIsCoverDense (B) J (Type u)
  let a : E.inverse.obj (associatedHomTypeSheaf M N) ≅ internalHomBasisSheaf M N :=
    ObjectProperty.isoMk _ (associatedHomBasisIso M N)
  exact E.functor.mapIso a.symm ≪≫ E.counitIso.app (associatedHomTypeSheaf M N)


end ProjectSinthome.EGAI.AssociatedSheaf
