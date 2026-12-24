import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRadialRepoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFullDescent

/-! An entire descending arm from any representative in the original
code is a geodesic to the independent sample of the repointed code. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

variable {p q : Observation} {G : I → I → Prop} {s t : I}

theorem Correspondence.symm (h : Correspondence p q G) :
    Correspondence q p (fun t s => G s t) :=
  ⟨h.1, h.2.2.1, h.2.1, fun _ _ _ _ a b => (h.2.2.2.1 _ _ _ _ a b).symm,
    fun _ _ a => (h.2.2.2.2 _ _ a).symm⟩

theorem Correspondence.label_eq (h : Correspondence p q G) (hq : MetricBounds q.1)
    (hst : G s t) : p.1.1.2 s + pathNegativeMinimum p.1.1.2 = q.1.2 (t, q.2) := by
  have h₁ := (h.2.2.2.2 _ _ hst).1
  have h₂ := h.symm.depth_eq hq
  unfold depth at h₂
  linarith only [h₁, h₂]

def Arm (p q : Observation) (G : I → I → Prop) (s t : I) (x y : ℝ → I) : Prop :=
  x 0 = s ∧ y 0 = t ∧ (∀ r, G (x r) (y r)) ∧
  (∀ r, 0 ≤ r → r ≤ q.1.2 (t, q.2) → q.1.2 (y r, q.2) = q.1.2 (t, q.2) - r) ∧
  (∀ a b, 0 ≤ a → a ≤ b → b ≤ q.1.2 (t, q.2) →
    p.1.1.2 (x a) - p.1.1.2 (x b) = b - a ∧
    circleLabelCost 1 (extend p.1.1.2) (x a) (x b) ≤ b - a ∧ q.1.2 (y a, y b) = b - a)

theorem Correspondence.exists_arm (h : Correspondence p q G)
    (hp : MetricBounds p.1) (hq : MetricBounds q.1) (hst : G s t) : ∃ x y, Arm p q G s t x y := by
  obtain ⟨x, hx, hL⟩ := exists_descent p.1.1.2 s
  rw [h.label_eq hq hst] at hL
  have hR (r : ℝ) : ∃ y, G (x r) y ∧ (r = 0 → y = t) := by
    by_cases hr : r = 0
    · exact ⟨t, by rwa [hr, hx], fun _ => rfl⟩
    obtain ⟨y, hy⟩ := h.2.1 (x r)
    exact ⟨y, hy, fun he => (hr he).elim⟩
  choose y hy hy₀ using hR
  have hend (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ q.1.2 (t, q.2)) :
      q.1.2 (y r, q.2) = q.1.2 (t, q.2) - r := by
    rw [← h.label_eq hq (hy r), ← h.label_eq hq hst]
    have hh := (hL 0 r le_rfl hr hr').1
    rw [hx] at hh
    linarith only [hh]
  refine ⟨x, y, hx, hy₀ 0 rfl, hy, hend, ?_⟩
  intro a b ha hab hb
  obtain ⟨he, hc⟩ := hL a b ha hab hb
  refine ⟨he, hc, le_antisymm ?_ ?_⟩
  · rw [← h.2.2.2.1 _ _ _ _ (hy a) (hy b)]
    exact (hp.2.2.2.2 _ _).trans hc
  have ht := hq.2.2.2.1 (y a) (y b) q.2
  rw [hend a ha (hab.trans hb), hend b (ha.trans hab) hb] at ht
  linarith only [ht]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
