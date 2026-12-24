import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

noncomputable section
open Set

namespace WP.Geometry.PlanarVertices

/-- A true planar interior rules out an affine line; no polygon order is an input. -/
theorem affineSpan_eq_top_of_hull_interior (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ))) :
    affineSpan ℝ (V : Set ℂ) = ⊤ :=
  affineSpan_eq_top_of_nonempty_interior ⟨c, hc⟩

theorem vectorSpan_finrank_two (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ))) :
    Module.finrank ℝ (vectorSpan ℝ (V : Set ℂ)) = 2 := by
  rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ ℂ ℂ
    (affineSpan_eq_top_of_hull_interior V c hc), finrank_top,
    Complex.finrank_real_complex]

theorem not_collinear_of_hull_interior (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ))) :
    ¬ Collinear ℝ (V : Set ℂ) := by
  intro h
  have hd := vectorSpan_finrank_two V c hc
  have hl := h.finrank_le_one
  omega

theorem three_le_card_of_hull_interior (V : Finset ℂ) (c : ℂ)
    (hc : c ∈ interior (convexHull ℝ (V : Set ℂ))) : 3 ≤ V.card := by
  have hn : (V : Set ℂ).Nonempty := convexHull_nonempty_iff.mp ⟨c, interior_subset hc⟩
  let : Nonempty V := hn.to_subtype
  have hrange : Set.range (fun v : V => (v : ℂ)) = (V : Set ℂ) := by ext w; simp
  have hd := finrank_vectorSpan_range_add_one_le ℝ (fun v : V => (v : ℂ))
  rw [hrange, vectorSpan_finrank_two V c hc, Fintype.card_coe] at hd
  exact hd

end WP.Geometry.PlanarVertices
