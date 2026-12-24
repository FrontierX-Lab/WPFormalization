import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointIsometry
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFirstDescent

/-! Read a geodesic from the original root to an independent mass sample
as a first descent ray of the repointed head. The old labels along this ray
are the centered distances to an independent mass sample in the new code. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

open Set Filter MeasureTheory WP.V5.Brownian.TangentCoding
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

private abbrev Triple := (C(I, ℝ) × C(I, ℝ)) × C(I × I, ℝ)
private abbrev Joint := Observation × Observation

def MetricBounds (w : Triple) : Prop :=
  (∀ s t, 0 ≤ w.2 (s, t)) ∧ (∀ s, w.2 (s, s) = 0) ∧
  (∀ s t, w.2 (s, t) = w.2 (t, s)) ∧
  (∀ s t u, w.2 (s, u) ≤ w.2 (s, t) + w.2 (t, u)) ∧
  (∀ s t, w.2 (s, t) ≤ circleLabelCost 1 (extend w.1.2) s t)

theorem ae_metricBounds {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∀ᵐ w ∂μ.toMeasure, MetricBounds w := by
  filter_upwards [ae_approximating_triples hφ hμ] with w hw
  obtain ⟨m, q, hm, ht⟩ := hw
  have htop := (tendsto_add_atTop_nat 1).comp hm
  have hd := tendstoUniformly_slotDistance (q := q) (hm := fun n => Nat.succ_pos (m n))
    htop ht.snd_nhds
  have hz : Tendsto (fun n => planeLabelPath (Nat.succ_pos (m n)) (scale (m n + 1)) (q n)) atTop
      (𝓝 (originalNormalizedRadialUnitPath (extend w.1.2))) := by
    rw [restrict_extend]
    exact ht.fst_nhds.snd_nhds
  exact ⟨limit_nonneg hd, limit_self hd, limit_comm hd, limit_triangle hd,
    limit_circle htop hz hd⟩

variable {p q : Observation} {G : I → I → Prop}

theorem Correspondence.depth_eq (h : Correspondence p q G) (hp : MetricBounds p.1) :
    depth q.1.1.2 = p.1.2 (0, p.2) := by
  obtain ⟨s, hs⟩ := h.2.1 p.2
  have h₁ := (h.2.2.2.2 p.2 s hs).2
  rw [hp.2.1] at h₁
  have hmin (t : I) : q.1.1.2 s ≤ q.1.1.2 t := by
    obtain ⟨x, hx⟩ := h.2.2.1 t
    have h₂ := (h.2.2.2.2 x t hx).2
    linarith only [h₁, h₂, hp.1 x p.2]
  rw [depth, pathNegativeMinimum_at _ s hmin]
  linarith only [h₁]

def RayLift (p q : Observation) (G : I → I → Prop) (x : ℝ → I) : Prop :=
  (∀ r, G (x r) (ray q.1.1.2 r)) ∧
  (∀ r, p.1.1.2 (x r) - p.1.1.2 0 =
    q.1.2 (ray q.1.1.2 r, q.2) - q.1.2 (0, q.2)) ∧
  (∀ r, 0 ≤ r → r ≤ depth q.1.1.2 → p.1.2 (0, x r) = r ∧
    p.1.2 (x r, p.2) = depth q.1.1.2 - r) ∧
  (∀ a b, 0 ≤ a → a ≤ b → b ≤ depth q.1.1.2 → p.1.2 (x a, x b) = b - a)

theorem Correspondence.exists_rayLift (h : Correspondence p q G)
    (hp : MetricBounds p.1) (hq : MetricBounds q.1) : ∃ x, RayLift p q G x := by
  choose x hx using fun r => h.2.2.1 (ray q.1.1.2 r)
  have hdepth := h.depth_eq hp
  have hend (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ depth q.1.1.2) :
      p.1.2 (x r, p.2) = depth q.1.1.2 - r := by
    have ht := (h.2.2.2.2 _ _ (hx r)).2
    rw [ray_read hr hr'] at ht
    linarith only [ht, hdepth]
  have hstep (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ depth q.1.1.2) :
      p.1.2 (x a, x b) = b - a := by
    apply le_antisymm
    · rw [h.2.2.2.1 _ _ _ _ (hx a) (hx b)]
      exact (hq.2.2.2.2 _ _).trans (ray_cost ha hab hb)
    have ht := hp.2.2.2.1 (x a) (x b) p.2
    rw [hend a ha (hab.trans hb), hend b (ha.trans hab) hb] at ht
    linarith only [ht]
  refine ⟨x, hx, fun r => (h.2.2.2.2 _ _ (hx r)).1, ?_, hstep⟩
  intro r hr hr'
  refine ⟨?_, hend r hr hr'⟩
  have he := hstep 0 r le_rfl hr hr'
  rw [h.2.2.2.1 _ _ _ _ (hx 0) (hx r), ray_zero, sub_zero] at he
  rw [h.2.2.2.1 _ _ _ _ h.1 (hx r), he]

theorem exists_radial_repointing {φ : ℕ → ℕ} {μ : ProbabilityMeasure Triple}
    (hφ : Tendsto φ atTop atTop)
    (hμ : Tendsto (fun n => planeTripleLaw (φ n)) atTop (𝓝 μ)) :
    ∃ ν : ProbabilityMeasure Joint, ν.map Prod.fst = μ.prod unitTimeLaw ∧
      ν.map Prod.snd = μ.prod unitTimeLaw ∧
      ∀ᵐ w ∂ν.toMeasure, MetricBounds w.1.1 ∧ MetricBounds w.2.1 ∧
        ∃ G, Correspondence w.1 w.2 G ∧ ∃ x, RayLift w.1 w.2 G x := by
  obtain ⟨ν, ha, hb, hν⟩ := exists_repointing hφ hμ
  have hf : MeasurePreserving Prod.fst ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_fst, congrArg ProbabilityMeasure.toMeasure ha⟩
  have hs : MeasurePreserving Prod.snd ν.toMeasure (μ.prod unitTimeLaw).toMeasure :=
    ⟨measurable_snd, congrArg ProbabilityMeasure.toMeasure hb⟩
  have hm : MeasurePreserving Prod.fst (μ.prod unitTimeLaw).toMeasure μ.toMeasure :=
    measurePreserving_fst
  have h := hm.quasiMeasurePreserving.ae (ae_metricBounds hφ hμ)
  refine ⟨ν, ha, hb, ?_⟩
  filter_upwards [hν, hf.quasiMeasurePreserving.ae h, hs.quasiMeasurePreserving.ae h]
    with w hw h₁ h₂
  obtain ⟨G, hG⟩ := hw
  exact ⟨h₁, h₂, G, hG, hG.exists_rayLift h₁ h₂⟩

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
