import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreePortalInsert

/-! Detection of failed tests in the original, unmodified labelled contour. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell

open Flux Visibility

variable {V : Type} {C : CyclicLabelledContour V} {a b E A T : ℕ}
  {l t r : Forest} {i : Fin 3} {x y d : ℤ} {right : Bool}
variable {p q s u B : ℕ} {H z w : ℤ} {v : Forest}
variable {K n m k : ℕ} {U : ℤ}

theorem Piece.root (hm : 0 < m) (t : PlaneLabelledTree m) (hx : x + d = 0) :
    Piece (originalPlaneLabelledTreeContour hm t).contour 0 (2 * m) (x + d)
      (originalPlaneSpatialTree t) := by
  rw [hx]
  exact ⟨by rw [original_size, Nat.zero_add], tracks_contour hm t, reads_contour hm t⟩

theorem Piece.leading (hp : Piece C 0 E (x + d) t) (hx : 0 ≤ x) (right : Bool) :
    Leading C E right d 0 E := by
  cases right
  · intro j hj
    rw [show j = 0 by omega, hp.ends.1]
    omega
  intro j hj hj'
  rw [show j = E by omega, ← hp.ends.2, hp.ends.1]
  omega

theorem lost_of_no_gate (hm : 0 < m) (t : PlaneLabelledTree m)
    (hK : 0 < K) (hn : 0 < n) (hU : 5000000 ≤ U) (hs : s ≤ K * n)
    (hx : x = -z - s) (ht : floorLabel (originalPlaneSpatialTree t) x ≤ 0)
    (h : ∀ i < k, ¬Gate (originalPlaneLabelledTreeContour hm t).contour
      (2 * m) right z s (64 * stepHeight K n i) B (z + s + U * levels K n i)) :
    lost K n B s U k x (originalPlaneSpatialTree t) := by
  by_contra he
  obtain ⟨hd, i, hi, f, v, hf, hv, hh⟩ := lost_compl he ht right
  have h₀ : 0 < levels K n 0 := by unfold levels stepHeight; positivity
  have h₁ : levels K n 0 ≤ levels K n i := Int.ofNat_le.mpr (stepHeight_mono K n (by omega))
  have hy := lt_of_lt_of_le h₀ h₁
  have hs' : (s : ℤ) ≤ levels K n 0 := by
    simpa only [levels, stepHeight, pow_zero, mul_one] using Int.ofNat_le.mpr hs
  have hp := Piece.root (x := x) (d := z + s) hm t (by omega)
  rw [level_next] at hf
  have hx' := hf.lower
  have hl := hp.leading (by omega) right
  have hp' : Piece (originalPlaneLabelledTreeContour hm t).contour 0 (2 * m) (x + (z + s))
      (plug f v) := by rw [hv]; exact hp
  obtain ⟨a, b, _, hb, hc, hr, hS⟩ :=
    hf.piece (by omega) hp' hl le_rfl (fun _ _ _ _ hj _ => ⟨Nat.zero_le _, hj⟩)
  apply h i hi
  unfold stages screens at hh
  exact success.gate hh hc hr hb hS hy (by unfold levels; push_cast; rfl)
    (hd.next hf hv) h₀.le h₁ (hs'.trans h₁) (mul_le_mul_of_nonneg_right hU hy.le)

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann.Width.Shell
