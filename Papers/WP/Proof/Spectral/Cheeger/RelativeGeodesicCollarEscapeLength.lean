import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicArc
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicHalfCollarPath

/-! The `2*w` bound for an essential relative arc with both endpoints on
the same half-collar waist in the boundary surgery of M.1. -/

namespace WP.Spectral.RelativeGeodesic

open Set Metric unitInterval
open scoped ENNReal

/-- When the radius-`w` neighborhoods of the endpoints lie inside the
same product half-collar, an essential arc has length at least `2*w`. -/
theorem essential_arc_same_halfCollar_length_ge_twice
    {S X : Type*} [TopologicalSpace S] [MetricSpace X]
    (U : Set X) (e : S × I ≃ₜ U) {x y : X} (hx : x ∈ U) (hy : y ∈ U)
    (h₀ : (e.symm ⟨x, hx⟩).2 = 0) (h₁ : (e.symm ⟨y, hy⟩).2 = 0)
    (γ : Path x y)
    (hEssential : ∀ β : Path x y,
      (∀ t, β t ∈ (fun q : S × I => (e q).val) '' {q | q.2 = 0}) →
      ¬ Nonempty (γ.Homotopy β))
    (p : ℝ → X) (hp : ∀ t : I, p t = γ t) {w : ℝ} (hw : 0 ≤ w)
    (hleft : ball x w ⊆ U) (hright : ball y w ⊆ U) :
    ENNReal.ofReal (2 * w) ≤ eVariationOn p (Icc 0 1) := by
  obtain ⟨t, ht⟩ := essential_path_exits_same_halfCollar U e hx hy h₀ h₁ γ hEssential
  have hp₀ : p 0 = x := (hp 0).trans γ.source
  have hp₁ : p 1 = y := (hp 1).trans γ.target
  refine arc_length_ge_twice_of_middle_distances p hw t.2 ?_ ?_
  · rw [hp₀, hp t, dist_comm]
    exact le_of_not_gt (fun h => ht (hleft h))
  · rw [hp₁, hp t]
    exact le_of_not_gt (fun h => ht (hright h))

end WP.Spectral.RelativeGeodesic
