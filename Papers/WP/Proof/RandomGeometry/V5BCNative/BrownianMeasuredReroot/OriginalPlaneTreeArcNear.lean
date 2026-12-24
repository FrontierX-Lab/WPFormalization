import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcGap
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeArcSuffix

/-! A bound on label discrepancy suffices for an upper comparison
with the limiting quotient distance. The number of edges may grow. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark

open Boltzmann.Width
variable {m N B d : ℕ} (hm : 0 < m) (q : PlaneLabelledTree m) (e z : C(ℝ, ℝ))
  {ε : ℝ} {s t : I}
local notation "C" => originalPlaneLabelledTreeContour hm q
local notation "L" => FiniteLabelledContour.contour (C)
local notation "G" => CyclicLabelledContour.successorGraph (L)
local notation "P" => finiteCodeProjection 1 e z

theorem walk_projection (hc : arcControl hm q e z d ε) (hd : 0 < d) (hε : 0 ≤ ε)
    (h : ¬largeRepeat (L) d d) (γ : ℕ → PlaneTreePoint q)
    (hg : ∀ i < N, (G).Adj (γ i) (γ (i + 1)))
    (hb : (N : ℤ) + (L).pointedLabel (γ N) - (L).pointedLabel (γ 0) ≤ B)
    (hs : represents hm q s (γ 0)) (ht : represents hm q t (γ N)) :
    dist ((P) s) ((P) t) ≤ scale m * N + 2 * (B + 1 : ℕ) * ε := by
  induction B using Nat.strong_induction_on generalizing N s γ with
  | h B ih =>
    rcases walk_break γ hg hb with h' | ⟨k, l, b, hn, he, hp, hr⟩
    · apply (directed_projection hm q e z hc hε h γ h' hs ht).trans
      push_cast
      linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) B) hε]
    obtain ⟨r, h₁⟩ := represents_exists hm q (γ k)
    obtain ⟨u, h₂⟩ := represents_exists hm q (γ (k + 1))
    have hh := directed_projection hm q e z hc hε h γ hp hs h₁
    have ha := arcControl.short hm q e z hc h₁ h₂
      ((SimpleGraph.dist_eq_one_iff_adj.mpr (hg k (by omega))).trans_le (by omega))
    rw [hn] at ht hr
    have h₃ := ih b (by omega) (N := l) (s := u) (fun i => γ (k + 1 + i))
      (fun i hi => hg _ (by omega)) hr h₂ ht
    rw [hn, he]
    push_cast at h₃ ⊢
    linarith only [hh, ha, h₃, hε, scale_pos m,
      dist_triangle ((P) s) ((P) r) ((P) u), dist_triangle ((P) s) ((P) u) ((P) t)]

theorem vertical_projection (hc : arcControl hm q e z d ε) (hd : 0 < d) (hε : 0 ≤ ε)
    (h : ¬largeRepeat (L) d d) (v w : PlaneTreePoint q)
    (hb : ((G).dist v w : ℤ) + (L).pointedLabel w - (L).pointedLabel v ≤ B)
    (hs : represents hm q s v) (ht : represents hm q t w) :
    dist ((P) s) ((P) t) ≤ scale m * (G).dist v w + 2 * (B + 1 : ℕ) * ε := by
  obtain ⟨p, hp⟩ := (C).repointed_successorGraph_connected.exists_walk_length_eq_dist v w
  rw [← hp]
  refine walk_projection hm q e z hc hd hε h p.getVert
    (fun i hi => p.adj_getVert_succ hi) ?_ ?_ ?_
  · rwa [p.getVert_length, p.getVert_zero, hp]
  · rwa [p.getVert_zero]
  rwa [p.getVert_length]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark
