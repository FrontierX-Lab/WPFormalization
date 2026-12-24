import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeVerticalMesh
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFanApproximation

/-! A quantitative estimate for a mesh in a finite observation,
tested against a fixed continuous pair of coding functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison Boltzmann

def shadows (n : ℕ) (x : Input n) (p : Observation) (B : ℕ) (ε : ℝ) : Prop :=
  ∀ s t : I, falls n x B (readVertex n x s) (readVertex n x t) →
    dist (proj p.1 s) (proj p.1 t) ≤ graphD n x (readVertex n x s) (readVertex n x t) + ε

private theorem error_sum {A a D ε : ℝ} {k : ℕ} (ha : a ≤ ε)
    (hε : 0 < ε) (hD : D ≤ A)
    (hk : 5 * ε ≤ A / 2 ^ k) :
    2 * D / 2 ^ k + 4 * a + ε ≤ 4 * A / 2 ^ k := by
  rw [mul_div_assoc, mul_div_assoc]
  linarith only [ha, hε, hk, div_le_div_of_nonneg_right hD (by positivity : 0 ≤ (2 : ℝ)^k)]

set_option maxHeartbeats 380000 in
-- Compare the two endpoints and the two possible orientations of each interior edge.
theorem mesh_bound {n : ℕ} {x : Input n} {p : Observation} {A R S T ε : ℝ} {k j B : ℕ}
    (hS : 0 ≤ S) (hε : 0 < ε) (hscale : scale (n + 1) ≤ ε)
    (h₀ : A⁻¹ ≤ spanLength n x) (h₁ : spanLength n x ≤ A)
    (hk : 5 * ε ≤ A / 2 ^ k) (hj : 5 * ε ≤ A / 2 ^ j)
    (hap : Approximates p (graphD n x) (readVertex n x) none x.2.1 ε)
    (hl : limited p A k R) (hs : limited p A j S) (hh : shadows n x p B ε)
    (hm : verticalMesh n x A k j B T) :
    dist (proj p.1 0) (proj p.1 p.2) ≤ spanLength n x + 2 * R + T * S + 5 * 2 ^ j * ε := by
  obtain ⟨s, bad, ht, hl₀, hr₀, hsteps⟩ := hm h₀ h₁
  have hD : 0 ≤ spanLength n x :=
    mul_nonneg (scale_pos _).le (Nat.cast_nonneg _)
  have ha : 0 ≤ spanLength n x / 2 ^ j + 5 * ε := by positivity
  have he := error_sum hscale hε le_rfl hk
  have hl' : dist (proj p.1 0) (proj p.1 (s 0)) ≤ R := by
    apply hl
    linarith only [he, hl₀, (abs_le.mp (hap.1 0 (s 0))).1]
  have hr' : dist (proj p.1 (s (2 ^ j))) (proj p.1 p.2) ≤ R := by
    apply hl
    linarith only [he, hr₀, (abs_le.mp (hap.2.1 (s (2 ^ j)))).1]
  refine (sum_vertical_mesh (proj p.1 ∘ s) _ _ hS ha ht hl' hr' ?_).trans_eq ?_
  · intro i hi
    obtain ⟨h₃, h₄⟩ := hsteps i hi
    simp only [Function.comp_apply]
    constructor
    · apply hs
      have hh₁ := error_sum hscale hε h₁ hj
      have hh₂ := div_nonneg hD (show 0 ≤ (2 : ℝ) ^ j by positivity)
      rw [mul_div_assoc] at hh₁
      linarith only [h₃, hh₁, hh₂, (abs_le.mp (hap.1 (s i) (s (i + 1)))).1]
    · intro hgood
      have h₅ : graphD n x (readVertex n x (s i)) (readVertex n x (s (i + 1))) + ε ≤
          spanLength n x / 2 ^ j + 5 * ε := by linarith only [h₃, hscale]
      refine le_trans ?_ h₅
      rcases h₄ hgood with hu | hu
      · exact hh _ _ hu
      · rw [dist_comm, graphD, pointDist_comm]
        exact hh _ _ hu
  · rw [mul_add, mul_div_cancel₀ _ (by positivity)]
    ring

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
