module

public import Mathlib.RingTheory.Localization.BaseChange

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Flat.Localization

/-! The localized tensor comparison in EGA I.1.3.12(i). -/

public section

namespace ProjectSinthome.EGAI.AssociatedSheaf

open Algebra TensorProduct

universe u

variable {R : Type u} [CommRing R]
variable (S : Submonoid R)
variable (M N : Type u) [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

local notation "Mₛ" => LocalizedModule S M
local notation "Nₛ" => LocalizedModule S N

/-- The tensor product over the localized ring agrees with the localization of the tensor product. -/
noncomputable def localizedTensorComparisonOverLocalization :
    Mₛ ⊗[Localization S] Nₛ ≃ₗ[Localization S]
      LocalizedModule S (M ⊗[R] N) := by
  let B := Localization S
  let eM : Mₛ ≃ₗ[B] B ⊗[R] M := LocalizedModule.equivTensorProduct S M
  let eN : Nₛ ≃ₗ[B] B ⊗[R] N := LocalizedModule.equivTensorProduct S N
  let eMN : LocalizedModule S (M ⊗[R] N) ≃ₗ[B] B ⊗[R] (M ⊗[R] N) :=
    LocalizedModule.equivTensorProduct S (M ⊗[R] N)
  let e₁ : Mₛ ⊗[B] Nₛ ≃ₗ[B] (B ⊗[R] M) ⊗[B] (B ⊗[R] N) :=
    AlgebraTensorModule.congr (R := B) (A := B) eM eN
  let e₂ : (B ⊗[R] M) ⊗[B] (B ⊗[R] N) ≃ₗ[B] B ⊗[R] (M ⊗[R] N) :=
    (AlgebraTensorModule.distribBaseChange R B M N).symm
  exact e₁.trans (e₂.trans eMN.symm)

@[simp]
theorem localizedTensorComparisonOverLocalization_mk_tmul (m : M) (n : N)
    (s t : S) :
    localizedTensorComparisonOverLocalization S M N
      (LocalizedModule.mk m s ⊗ₜ[Localization S] LocalizedModule.mk n t) =
        LocalizedModule.mk (m ⊗ₜ[R] n) (s * t) := by
  simp [localizedTensorComparisonOverLocalization, Localization.mk_mul]

section Hom

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.FinitePresentation R M]

/-- Localization of Hom with finitely presented source gives the Hom of the localizations. -/
@[expose]
noncomputable def localizedHomComparison (S : Submonoid R) :
    LocalizedModule S (M →ₗ[R] N) ≃ₗ[Localization S]
      (LocalizedModule S M →ₗ[Localization S] LocalizedModule S N) :=
  (LocalizedModule.equivTensorProduct S _) ≪≫ₗ
    (Module.FinitePresentation.isBaseChange_map R M N (Localization S)).equiv ≪≫ₗ
      (LinearEquiv.arrowCongr (LocalizedModule.equivTensorProduct S M).symm
        (LocalizedModule.equivTensorProduct S N).symm)

end Hom

end ProjectSinthome.EGAI.AssociatedSheaf
