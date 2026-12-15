module

public import ProjectSinthome.EGAI.QuasicoherentFunctoriality

/-! The canonical map for Hom under affine base change in EGA I.1.6.8. -/

public section

open AlgebraicGeometry CategoryTheory
open scoped ChangeOfRings

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {R S : CommRingCat.{u}} (a : R ⟶ S) (M N : ModuleCat.{u} R)

local notation "H" => ModuleCat.of R (M →ₗ[R] N)
local notation "L" => Scheme.Modules.pullback (Spec.map a)
local notation "E" => ModuleCat.extendScalars a.hom
set_option quotPrecheck false in
local notation "T" => ModuleCat.of S ((E).obj M →ₗ[S] (E).obj N)

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.6.8. The canonical map on inverse images of associated Hom
modules is determined by sending each original map to its inverse image.
The extension unit gives the test sections in this characterization. -/
theorem affineSheafHomBaseChange_unique
    (k : (L).obj (tilde H) ⟶ tilde T)
    (hk : ∀ f : (M : Type u) →ₗ[(R : Type u)] (N : Type u),
      (tilde.fullyFaithfulFunctor.preimage ((tildePullbackIso a).inv.app H ≫ k))
          ((1 : S) ⊗ₜ[R, a.hom] f) = ((E).map (ModuleCat.ofHom f)).hom) :
    k = affineSheafHomBaseChange a M N := by
  let b : (E).obj H ⟶ T :=
    tilde.fullyFaithfulFunctor.preimage ((tildePullbackIso a).inv.app H ≫ k)
  have hb : b = affineHomBaseChange a M N := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro f
    exact (hk f).trans (affineHomBaseChange_unit a M N f).symm
  let U := tilde.fullyFaithfulFunctor (R := S)
  have hb' : (tilde.functor S).map b = (tildePullbackIso a).inv.app H ≫ k :=
    U.map_preimage _
  rw [hb] at hb'
  change k = (tildePullbackIso a).hom.app H ≫ (tilde.functor S).map (affineHomBaseChange a M N)
  rw [hb', Iso.hom_inv_id_app_assoc]

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
