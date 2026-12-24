import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeSwapFrequency

/-! Every descending path in the new coding becomes an exact descending
path of the old coding when followed in reverse. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
open FiniteLabelledContour

variable {U V : Type} {l n : ℕ}

theorem down_dist {c : CyclicLabelledContour U} {u v : Option U} (h : c.Down u v) :
    c.successorGraph.dist v none + 1 = c.successorGraph.dist u none := by
  have h₁ := c.down_pointedLabel h
  have h₂ := pointed_dist c u
  have h₃ := pointed_dist c v
  omega

theorem down_of_dist {c : CyclicLabelledContour U} {u v : Option U}
    (h : c.successorGraph.dist u v = 1)
    (he : c.successorGraph.dist v none + 1 = c.successorGraph.dist u none) : c.Down u v := by
  have hd : c.Down u v ∨ c.Down v u := SimpleGraph.dist_eq_one_iff_adj.mp h
  exact hd.resolve_right (fun hh => by have := down_dist hh; omega)

theorem descending_isometry (a : FiniteLabelledContour U l) (γ : ℕ → Option U)
    (m : ℕ) (hd : ∀ i < m, a.contour.Down (γ i) (γ (i + 1))) :
    a.contour.successorGraph.dist (γ m) (γ 0) = m ∧
    a.contour.successorGraph.dist (γ m) none + m = a.contour.successorGraph.dist (γ 0) none := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hl, hr⟩ := ih (fun i hi => hd i (by omega))
    have he := down_dist (hd m (by omega))
    have ha : a.contour.successorGraph.dist (γ (m + 1)) (γ m) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr (hd m (by omega)))
    have hb := a.repointed_successorGraph_connected.dist_triangle
      (u := γ (m + 1)) (v := γ m) (w := γ 0)
    have hc := a.repointed_successorGraph_connected.dist_triangle
      (u := γ 0) (v := γ (m + 1)) (w := none)
    rw [SimpleGraph.dist_comm (u := γ 0) (v := γ (m + 1))] at hc
    omega

theorem Alignment.reverse_down {a : FiniteLabelledContour U l} {A : a.OppositeCornerPairing}
    {b : FiniteLabelledContour V n} {B : b.OppositeCornerPairing}
    {e : Dart l ≃ Dart n} {φ : Option U ≃ Option V} (h : Alignment a A b B e φ)
    (γ : ℕ → Option U) (h₀ : φ (γ 0) = none)
    {m : ℕ} (hd : ∀ i < m, a.contour.Down (γ i) (γ (i + 1))) :
    ∀ i < m, b.contour.Down (φ (γ (m - i))) (φ (γ (m - (i + 1)))) := by
  intro i hi
  let j := m - (i + 1)
  have hj : j < m := by unfold j; omega
  have h₁ := (descending_isometry a γ (j + 1) (fun t ht => hd t (by omega))).1
  have h₂ := (descending_isometry a γ j (fun t ht => hd t (by omega))).1
  have hi' : m - i = j + 1 := by unfold j; omega
  rw [hi']
  apply down_of_dist
  · rw [h.2.2.2]
    exact SimpleGraph.dist_eq_one_iff_adj.mpr (Or.inr (hd j hj))
  · rw [← h₀, h.2.2.2, h.2.2.2, h₁]
    exact congrArg (· + 1) h₂

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width
