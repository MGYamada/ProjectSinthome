module

public import ProjectSinthome.EGAI.AssociatedSheaf.Tensor
public import ProjectSinthome.EGAI.AssociatedSheaf.Restriction

/-! Basic-open Hom of associated modules in EGA I.1.3.12(ii). -/

public section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory

namespace ProjectSinthome.EGAI.AssociatedSheaf

universe u
variable {R : CommRingCat.{u}}
variable (M N : ModuleCat.{u} R)

/-- Full faithfulness of `tilde` identifies the preceding sheaf maps with
linear maps of localized modules. -/
@[expose]
noncomputable def restrictTildeHomToLocalizedLinearMap (f : R) :
    (((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (f : R)))))).obj (tilde M)) ⟶
      ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
      (algebraMap R (Localization.Away (f : R)))))).obj (tilde N))) ≃
      (LocalizedModule.Away (f : R) M →ₗ[Localization.Away (f : R)]
        LocalizedModule.Away (f : R) N) :=
  (Iso.homCongr (restrictTildeAwayIso f M) (restrictTildeAwayIso f N)).trans
    (tilde.fullyFaithfulFunctor.homEquiv.symm.trans ModuleCat.homEquiv)

/-- The basic-open sections of the associated sheaf of module maps correspond
canonically to morphisms between the actual restrictions of the two associated
module sheaves. This is the comparison used in EGA I.1.3.12(ii). -/
@[expose]
noncomputable def basicOpenTildeHomSectionsEquiv (f : R)
    [Module.FinitePresentation (R : Type u) M] :
    (((modulesSpecToSheaf.obj (tilde (ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))))).presheaf.obj
      (Opposite.op (PrimeSpectrum.basicOpen (f : R))))) ≃
      (((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (f : R)))))).obj (tilde M)) ⟶
        ((Scheme.Modules.restrictFunctor (Spec.map (CommRingCat.ofHom
        (algebraMap R (Localization.Away (f : R)))))).obj (tilde N))) := by
  let e : LocalizedModule.Away (f : R) ((M : Type u) →ₗ[(R : Type u)] (N : Type u)) ≃ₗ[Localization.Away (f : R)]
      (LocalizedModule.Away (f : R) M →ₗ[Localization.Away (f : R)]
        LocalizedModule.Away (f : R) N) :=
    localizedHomComparison (R := (R : Type u)) (M := (M : Type u)) (N := (N : Type u))
      (Submonoid.powers (f : R))
  exact (basicOpenSectionsIso (ModuleCat.of R ((M : Type u) →ₗ[(R : Type u)] (N : Type u))) f).symm.toEquiv.trans
    (e.toEquiv.trans (restrictTildeHomToLocalizedLinearMap M N f).symm)

end ProjectSinthome.EGAI.AssociatedSheaf
