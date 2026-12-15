module

public import ProjectSinthome.EGAI.QuasicoherentAlgebra
public import Mathlib.RingTheory.Adjoin.Basic

/-! Associated sheaves of generated subalgebras in EGA I.1.3.14. -/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace ProjectSinthome.EGAI.QuasicoherentFunctoriality

variable {R S T : CommRingCat.{u}} (φ : R ⟶ S) (ψ : R ⟶ T)
  (χ : S ⟶ T) (h : φ ≫ χ = ψ)

set_option backward.isDefEq.respectTransparency false in
/-- The map of associated affine algebras on sections commutes with the
canonical restrictions from the global algebra. -/
theorem associatedAlgebraSheafMap_on_sections (U : (Spec R).Opens) :
    affineAlgebraSectionMap φ U ≫ (associatedAlgebraSheafMap φ ψ χ h).right.hom.app (op U) =
      χ ≫ affineAlgebraSectionMap ψ U := by
  let q : affineCommAlgebraSheaf φ ⟶ affineCommAlgebraSheaf ψ :=
    (associatedAlgebraSheafMap φ ψ χ h).right
  change affineAlgebraSectionMap φ U ≫ q.hom.app (op U) = _
  have hq : affineAlgebraSectionMap φ ⊤ ≫ q.hom.app (op ⊤) =
      χ ≫ affineAlgebraSectionMap ψ ⊤ := associatedAlgebraSheafMap_on_global φ ψ χ h
  rw [← affineAlgebraSectionMap_naturality φ U.leTop, Category.assoc, q.hom.naturality,
    ← Category.assoc, hq, Category.assoc,
    affineAlgebraSectionMap_naturality ψ U.leTop]

section Adjoin

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  (P : Submodule A B) (f : A)

local notation "C" => Algebra.adjoin A (P : Set B)
local notation "R₀" => CommRingCat.of A
local notation "B₀" => CommRingCat.of B
local notation "C₀" => CommRingCat.of (↥C)
local notation "p" => (CommRingCat.ofHom (algebraMap A (↥C)))
local notation "b" => (CommRingCat.ofHom (algebraMap A B))
set_option quotPrecheck false in
local notation "c" => (CommRingCat.ofHom ((C).val.toRingHom))
local notation "U₀" => (PrimeSpectrum.basicOpen f)

/-- The map from the associated algebra of the generated subalgebra to the
associated algebra of the ambient algebra. -/
noncomputable def affineAdjoinSheafMap :
    Under.mk (affineCommAlgebraSheafHom (R := R₀) (S := C₀) p) ⟶
      Under.mk (affineCommAlgebraSheafHom (R := R₀) (S := B₀) b) :=
  associatedAlgebraSheafMap p b c (CommRingCat.hom_ext (RingHom.ext (fun _ => rfl)))

set_option backward.isDefEq.respectTransparency false in
/-- EGA I.1.3.14. On a principal open, the image of the associated subalgebra
is generated over the structure ring by the restrictions of the generators. -/
theorem affineAdjoinSheafMap_basicOpen_range :
    let T := (affineCommAlgebraSheaf b).obj.obj (op U₀)
    let : Algebra Γ(Spec R₀, U₀) T :=
      ((affineCommAlgebraSheafHom b).hom.app (op U₀)).hom.toAlgebra
    Set.range ((affineAdjoinSheafMap P).right.hom.app (op U₀)) =
      (Algebra.adjoin Γ(Spec R₀, U₀)
        ((affineAlgebraSectionMap b U₀) '' (P : Set B)) : Set T) := by
  let V : (Spec R₀).Opens := U₀
  let B' := (affineCommAlgebraSheaf b).obj.obj (op V)
  let C' := (affineCommAlgebraSheaf p).obj.obj (op V)
  let A' := Γ(Spec R₀, V)
  let β : A' ⟶ B' := (affineCommAlgebraSheafHom b).hom.app (op V)
  let γ : A' ⟶ C' := (affineCommAlgebraSheafHom p).hom.app (op V)
  let : Algebra A' B' := β.hom.toAlgebra
  let : Algebra A' C' := γ.hom.toAlgebra
  let : Algebra C C' := (affineAlgebraSectionMap p V).hom.toAlgebra
  let : IsLocalization.Away (algebraMap A C f) C' := isLocalization_affine_sections p f
  let k : C' ⟶ B' := (affineAdjoinSheafMap P).right.hom.app (op V)
  let D := Algebra.adjoin A' ((affineAlgebraSectionMap b V) '' (P : Set B))
  change Set.range k = (D : Set B')
  have hk : γ ≫ k = β :=
    congrArg (fun g : (Spec R₀).sheaf ⟶ affineCommAlgebraSheaf b => g.hom.app (op V))
      (Under.w (affineAdjoinSheafMap P))
  let k' : C' →ₐ[A'] B' :=
    { __ := k.hom
      commutes' := fun x => DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hk) x }
  let ρ : R₀ ⟶ A' := (Scheme.ΓSpecIso R₀).inv ≫ (Spec R₀).presheaf.map V.leTop.op
  have hρ (x : A) : affineAlgebraSectionMap b V (algebraMap A B x) = algebraMap A' B' (ρ x) :=
    (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp
      (affineCommAlgebraSheafHom_on_global b V)) x).symm
  have hD (x : B) (hx : x ∈ C) : affineAlgebraSectionMap b V x ∈ D := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap x => rw [hρ]; exact Subalgebra.algebraMap_mem D _
    | add x y hx hy hx' hy' => rw [map_add]; exact D.add_mem hx' hy'
    | mul x y hx hy hx' hy' => rw [map_mul]; exact D.mul_mem hx' hy'
  let j : C →+* D := ((affineAlgebraSectionMap b V).hom.comp (C).val.toRingHom).codRestrict
    D (fun x => hD x x.property)
  have hu : IsUnit (j (algebraMap A C f)) := by
    have hu' : IsUnit (ρ f) := by
      change IsUnit (algebraMap A ((Spec.structureSheaf A).obj.obj (op U₀)) f)
      exact IsLocalization.Away.algebraMap_isUnit (S := (Spec.structureSheaf A).obj.obj (op U₀)) f
    have he : j (algebraMap A C f) = algebraMap A' D (ρ f) := by
      apply Subtype.ext
      exact hρ f
    rw [he]
    exact hu'.map (algebraMap A' D)
  let l : C' →+* D := IsLocalization.Away.lift (algebraMap A C f) hu
  have hcomm : affineAlgebraSectionMap p V ≫ k = c ≫ affineAlgebraSectionMap b V :=
    associatedAlgebraSheafMap_on_sections p b c _ V
  have hl : D.val.toRingHom.comp l = k.hom := by
    apply IsLocalization.ringHom_ext (.powers (algebraMap A C f))
    apply RingHom.ext
    intro x
    change (l (algebraMap C C' x) : B') = k (algebraMap C C' x)
    rw [IsLocalization.Away.lift_eq]
    exact (DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hcomm) x).symm
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact (DFunLike.congr_fun hl z) ▸ (l z).property
  · change (D : Set B') ⊆ (k'.range : Set B')
    apply Algebra.adjoin_le
    rintro _ ⟨x, hx, rfl⟩
    let y : C := ⟨x, Algebra.subset_adjoin hx⟩
    refine ⟨algebraMap C C' y, ?_⟩
    exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hcomm) y

set_option backward.isDefEq.respectTransparency false in
/-- The associated subalgebra embeds on every basic open. -/
theorem affineAdjoinSheafMap_basicOpen_injective :
    Function.Injective ((affineAdjoinSheafMap P).right.hom.app (op U₀)) := by
  let V : (Spec R₀).Opens := U₀
  let B' := (affineCommAlgebraSheaf b).obj.obj (op V)
  let C' := (affineCommAlgebraSheaf p).obj.obj (op V)
  let : Algebra C C' := (affineAlgebraSectionMap p V).hom.toAlgebra
  let : Algebra B B' := (affineAlgebraSectionMap b V).hom.toAlgebra
  let : IsLocalization.Away (algebraMap A C f) C' := isLocalization_affine_sections p f
  let : IsLocalization.Away ((C).val.toRingHom (algebraMap A C f)) B' :=
    isLocalization_affine_sections b f
  let k : C' ⟶ B' := (affineAdjoinSheafMap P).right.hom.app (op V)
  let l : C' →+* B' := IsLocalization.Away.map C' B' (C).val.toRingHom (algebraMap A C f)
  have hcomm : affineAlgebraSectionMap p V ≫ k = c ≫ affineAlgebraSectionMap b V :=
    associatedAlgebraSheafMap_on_sections p b c _ V
  have he : k.hom = l := by
    apply IsLocalization.ringHom_ext (.powers (algebraMap A C f))
    apply RingHom.ext
    intro x
    change k (algebraMap C C' x) = l (algebraMap C C' x)
    have hx := DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp hcomm) x
    change k (algebraMap C C' x) = algebraMap B B' ((C).val x) at hx
    exact hx.trans (IsLocalization.map_eq _ x).symm
  change Function.Injective k.hom
  rw [he]
  apply (IsLocalization.Away.map_injective_iff B' (C).val.toRingHom (algebraMap A C f)).mpr
  intro z hz
  have heq : z = 0 := Subtype.ext hz
  subst z
  exact ⟨0, mul_zero _⟩

set_option backward.isDefEq.respectTransparency false in
/-- The associated subalgebra is a subobject of the ambient affine algebra sheaf. -/
theorem affineAdjoinSheafMap_mono :
    Mono (affineAdjoinSheafMap P).right := by
  constructor
  intro Y u v h
  apply Sheaf.hom_ext
  apply TopCat.Sheaf.hom_ext _ _ PrimeSpectrum.isBasis_basic_opens
  intro f
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let V : (Spec R₀).Opens := PrimeSpectrum.basicOpen f
  have h' := congrArg (fun k => k.hom.app (op V)) h
  change u.hom.app (op V) ≫ (affineAdjoinSheafMap P).right.hom.app (op V) =
    v.hom.app (op V) ≫ (affineAdjoinSheafMap P).right.hom.app (op V) at h'
  let y : Y.obj.obj (op V) := x
  let T := (affineCommAlgebraSheaf b).obj.obj (op V)
  have h'' := congrArg (fun g : Y.obj.obj (op V) ⟶ T => g y) h'
  exact affineAdjoinSheafMap_basicOpen_injective P f h''

set_option backward.isDefEq.respectTransparency false in
/-- Equivalently, the image is the algebra generated by the localized span of
the original submodule on each principal open. -/
theorem affineAdjoinSheafMap_basicOpen_range_span :
    let T := (affineCommAlgebraSheaf b).obj.obj (op U₀)
    letI : Algebra Γ(Spec R₀, U₀) T :=
      ((affineCommAlgebraSheafHom b).hom.app (op U₀)).hom.toAlgebra
    Set.range ((affineAdjoinSheafMap P).right.hom.app (op U₀)) =
      (Algebra.adjoin Γ(Spec R₀, U₀)
        (Submodule.span Γ(Spec R₀, U₀)
          ((affineAlgebraSectionMap b U₀) '' (P : Set B)) : Set T) : Set T) := by
  dsimp only
  rw [Algebra.adjoin_span]
  exact affineAdjoinSheafMap_basicOpen_range P f

end Adjoin

end ProjectSinthome.EGAI.QuasicoherentFunctoriality
