module

public import ProjectSinthome.EGAI.AssociatedSheaf.Exact
public import Mathlib.CategoryTheory.Subobject.Lattice
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Mathlib.Algebra.Category.ModuleCat.Images
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-! Sums and intersections of affine associated subsheaves in EGA I.1.3.10. -/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace ProjectSinthome.EGAI.AssociatedSheaf

variable {R : CommRingCat.{u}} {M N : ModuleCat R}

/-- A submodule, viewed as a subobject of `M`, gives a subsheaf of `M̃`. -/
noncomputable def tildeSubobject (S : Subobject M) : Subobject ((tilde.functor R).obj M) :=
  @Subobject.mk _ _ _ _ ((tilde.functor R).map S.arrow) ((tilde.functor R).map_mono S.arrow)

/-- EGA I.1.3.10, containment is preserved and reflected. -/
theorem tildeSubobject_le_iff {S T : Subobject M} : tildeSubobject S ≤ tildeSubobject T ↔ S ≤ T := by
  let F := tilde.functor R
  have := F.map_mono S.arrow
  have := F.map_mono T.arrow
  change Subobject.mk (F.map S.arrow) ≤ Subobject.mk (F.map T.arrow) ↔ S ≤ T
  constructor
  · intro h
    let g := Subobject.ofMkLEMk (F.map S.arrow) (F.map T.arrow) h
    apply Subobject.le_of_comm (F.preimage g)
    apply F.map_injective
    simp [g]
  · intro h
    exact Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE S T h)) (by rw [← F.map_comp]; simp)

/-- EGA I.1.3.10.2, intersections of submodules go to intersections of subsheaves. -/
theorem tildeSubobject_inf (S T : Subobject M) :
    tildeSubobject (S ⊓ T) = tildeSubobject S ⊓ tildeSubobject T := by
  let F := tilde.functor R
  have := F.preservesFiniteLimits_of_preservesHomology
  refine le_antisymm (le_inf (tildeSubobject_le_iff.mpr inf_le_left)
    (tildeSubobject_le_iff.mpr inf_le_right)) ?_
  let U := tildeSubobject S ⊓ tildeSubobject T
  have := F.map_mono S.arrow
  have := F.map_mono T.arrow
  have := F.map_mono (S ⊓ T).arrow
  change U ≤ Subobject.mk (F.map (S ⊓ T).arrow)
  let l := U.ofLEMk (F.map S.arrow) (show U ≤ tildeSubobject S from inf_le_left)
  let r := U.ofLEMk (F.map T.arrow) (show U ≤ tildeSubobject T from inf_le_right)
  have h : l ≫ F.map S.arrow = r ≫ F.map T.arrow := by
    calc
      _ = U.arrow := Subobject.ofLEMk_comp _
      _ = _ := (Subobject.ofLEMk_comp _).symm
  let sq := F.map_isPullback (Subobject.inf_isPullback S T)
  refine Subobject.le_mk_of_comm (sq.lift l r h) ?_
  calc
    sq.lift l r h ≫ F.map (S ⊓ T).arrow =
        sq.lift l r h ≫ F.map (Subobject.ofLE (S ⊓ T) S inf_le_left) ≫ F.map S.arrow := by
      rw [← F.map_comp, Subobject.ofLE_arrow]
    _ = l ≫ F.map S.arrow := sq.lift_fst_assoc l r h _
    _ = U.arrow := Subobject.ofLEMk_comp _

private theorem tildeSubobject_image (f : N ⟶ M) :
    tildeSubobject (imageSubobject f) = imageSubobject ((tilde.functor R).map f) := by
  let F := tilde.functor R
  have := F.preservesFiniteLimits_of_preservesHomology
  have := F.map_mono (imageSubobject f).arrow
  change Subobject.mk (F.map (imageSubobject f).arrow) = imageSubobject (F.map f)
  let e := F.mapIso (imageSubobjectIso f) ≪≫ (PreservesImage.iso F f).symm ≪≫
    (imageSubobjectIso (F.map f)).symm
  apply Subobject.mk_eq_of_comm _ e
  simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    imageSubobject_arrow', PreservesImage.inv_comp_image_ι_map, ← F.map_comp,
    imageSubobject_arrow]

/-- EGA I.1.3.10.1, sums of submodules go to sums of subsheaves. -/
theorem tildeSubobject_sup (S T : Subobject M) :
    tildeSubobject (S ⊔ T) = tildeSubobject S ⊔ tildeSubobject T := by
  let F := tilde.functor R
  have := F.map_mono S.arrow
  have := F.map_mono T.arrow
  rw [Subobject.sup_eq_imageSubobject S T, tildeSubobject_image, Subobject.sup_eq_imageSubobject]
  let e := coprod.mapIso (Subobject.underlyingIso (F.map S.arrow))
    (Subobject.underlyingIso (F.map T.arrow)) ≪≫ PreservesColimitPair.iso F (S : _) (T : _)
  have he : e.hom ≫ F.map (coprod.desc S.arrow T.arrow) =
      coprod.desc (tildeSubobject S).arrow (tildeSubobject T).arrow := by
    apply coprod.hom_ext
    · simp [e, PreservesColimitPair.iso_hom, ← F.map_comp, tildeSubobject]
      erw [coprod.inl_desc]
    · simp [e, PreservesColimitPair.iso_hom, ← F.map_comp, tildeSubobject]
      erw [coprod.inr_desc]
  rw [← he]
  exact (imageSubobject_iso_comp e.hom _).symm

section IdealAction

open scoped TensorProduct

variable {R : CommRingCat.{u}} (I : Ideal R) (M : ModuleCat R)

/-- Multiplication by an ideal on a module, as a map from the tensor product. -/
@[expose]
noncomputable def idealActionMap :
    ModuleCat.of R (I ⊗[R] M) ⟶ M :=
  ModuleCat.ofHom ((TensorProduct.lid R M).toLinearMap ∘ₗ I.subtype.rTensor M)

@[simp]
theorem idealActionMap_tmul (r : I) (m : M) :
    idealActionMap I M (r ⊗ₜ[R] m) = (r : R) • m := rfl

/-- The ideal product of a module is the image of the ideal action map. -/
theorem range_idealActionMap :
    LinearMap.range (idealActionMap I M).hom = I • (⊤ : Submodule R M) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.inductionOn with
    | tmul r m => exact Submodule.smul_mem_smul r.property Submodule.mem_top
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  · apply Submodule.smul_le.mpr
    intro r hr m _
    exact ⟨(⟨r, hr⟩ : I) ⊗ₜ[R] m, rfl⟩

/-- The sheaf associated to the ideal product is the image of the associated
ideal action map. -/
noncomputable def tildeIdealActionImageIso :
    tilde (ModuleCat.of R (↥(I • (⊤ : Submodule R M) : Submodule R M))) ≅
      image (tilde.map (idealActionMap I M)) := by
  let f := idealActionMap I M
  have h := range_idealActionMap I M
  let e := eqToIso (congrArg (fun P : Submodule R M => ModuleCat.of R P) h.symm)
  let T := tilde.functor R
  have hT := T.preservesFiniteLimits_of_preservesHomology
  exact T.mapIso (e ≪≫ (ModuleCat.imageIsoRange f).symm) ≪≫ (PreservesImage.iso T f).symm

end IdealAction

end ProjectSinthome.EGAI.AssociatedSheaf
