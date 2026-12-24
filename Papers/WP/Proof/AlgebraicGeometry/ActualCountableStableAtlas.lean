import Papers.WP.Proof.AlgebraicGeometry.ActualPencilAffineRefinement
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilFiniteSubcover
import Papers.WP.Proof.AlgebraicGeometry.ActualPencilRetest
import Papers.WP.Proof.AlgebraicGeometry.ActualStableMarkedSmoothAtlas

/-! A countable smooth affine étale presentation, tested on arbitrary complex schemes. -/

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

open PencilGrad

theorem countable_atlas (hr : 2 < 2 * g + n) :
    ∃ (J : Type) (Z : J → Model g n), Countable J ∧ (∀ j, IsAffine (Z j).base) ∧
      (∀ j, Smooth (Z j).ground) ∧
      ∀ {T : Scheme.{0}} (q : T ⟶ K) (D : StableMarkedCurveFamily T g n), AtlasAt Z q D := by
  classical
  obtain ⟨I, X, hX, ha⟩ := exists_stable_marked_etale_atlas hr
  let _ : ∀ i, LocallyOfFinitePresentation (X i).ground := hX
  obtain ⟨ι, Y, hY, hf, hb⟩ := affine_refinement (Y := X) ha
  let _ : ∀ i, LocallyOfFinitePresentation (Y i).ground := hf
  let _ : ∀ m, CompactSpace ↥(models hr m).base := compact_models hr
  choose s hs using fun m : ℕ => finite_selection (Y := Y) hb
    (models hr m).ground (models hr m).family
  let J := Σ m : ℕ, ↥(s m)
  let a : J → ι := fun j => j.2.1
  let Z := fun j : J => Y (a j)
  let _ : ∀ j, LocallyOfFinitePresentation (Z j).ground := fun j => hf _
  refine ⟨J, Z, inferInstance, fun j => hY _, fun j =>
    smooth_atlas (Y := Y) (SocleLift.unobstructed g n) hb (a j),
    (atlas_iff_complex_and_etale hr).mpr ⟨retest hr ?_, ?_⟩⟩
  · intro m
    exact hs m a fun i hi => ⟨⟨m, i, hi⟩, rfl⟩
  · intro B _ _ _ D i W C hC
    exact ((atlas_iff_complex_and_etale (Y := Y) hr).mp hb).2 B D (a i) C hC

end WP.AlgebraicGeometry.MarkedCurves.PencilSlice
