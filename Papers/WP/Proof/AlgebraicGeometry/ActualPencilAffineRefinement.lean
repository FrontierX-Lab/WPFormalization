import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedEtaleAtlas
import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteAffineMarkedCover

/-! Affine refinement of an atlas on all base schemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Module
open WP.Geometry.Prestable TopologicalSpace
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.PencilSlice

open StableMarkedFamilyOver
local notation "K" => Spec (CommRingCat.of ℂ)
variable {g n : ℕ}

variable {ι : Type} {Y : ι → Model g n}
    [∀ i, LocallyOfFinitePresentation (Y i).ground]
    (h : ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Y q D)

include h in
theorem affine_refinement :
    ∃ (J : Type) (Z : J → Model g n), (∀ i, IsAffine (Z i).base) ∧
      (∀ i, LocallyOfFinitePresentation (Z i).ground) ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Z q D := by
  classical
  let J := Σ i : ι, ↥(Y i).base
  choose R f hf hc using fun j : J => Scheme.exists_Spec_apply_eq j.2
  let Z := fun j : J => pointed (f j ≫ (Y j.1).ground) (cartesianStableFamily (Y j.1).family (f j))
  refine ⟨J, Z, fun i => inferInstanceAs (IsAffine (Spec (R i))),
    fun i => inferInstanceAs (LocallyOfFinitePresentation (f i ≫ (Y i.1).ground)), ?_⟩
  intro T q D
  obtain ⟨P, C, hu, he, hv⟩ := h q D
  refine ⟨fun j => pullback (C j.1).right (f j),
    fun j => (C j.1).restrictRight (f j),
    fun j => (C j.1).restrictRight_universal (f j) (hu _),
    fun j => (C j.1).restrictRight_etale (f j), ?_⟩
  intro x
  obtain ⟨i, z, hz⟩ := hv x
  let j : J := ⟨i, (C i).right z⟩
  obtain ⟨y, hy⟩ := hc j
  obtain ⟨w, hw, _⟩ := Scheme.exists_preimage_of_isPullback
    (IsPullback.of_hasPullback (C i).right (f j)) z y hy.symm
  refine ⟨j, w, ?_⟩
  change (pullback.fst (C i).right (f j) ≫ (C i).left) w = x
  rw [Scheme.Hom.comp_apply, hw, hz]

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
