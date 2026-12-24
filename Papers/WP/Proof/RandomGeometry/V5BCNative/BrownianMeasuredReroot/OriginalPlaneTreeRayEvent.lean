import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRaySeparation
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeFanApproximation

/-! On a finite labelled tree the reference path is determined by the first
descent of its own interpolated head. The side arm is allowed a small
geodesic error, much smaller than the separation from the reference path. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open LimitComparison

def awayRay (A : ℝ) (k j i : ℕ) : Set Observation :=
  canonicalMiss A k j i \ nearLevel (2 ^ j) i ((3 / 2) ^ j)

def firstPoint (n : ℕ) (x : Input n) (r : ℝ) : x.1.Point :=
  readVertex n x (ray (observe n x).1.1.2 r)

def rayEvent (A : ℝ) (k j i n : ℕ) (x : Input n) : Prop :=
  let N := (2 ^ j + 1 : ℕ)
  let m := (i + 1 : ℕ)
  let D := graphD n x
  2 ^ (j - k) ≤ i ∧ i + 2 ^ (j - k) < 2 ^ j ∧
  ∃ (z : ℝ → x.1.Point) (a R ε : ℝ), 0 < a ∧ scale (n + 1) ≤ ε ∧ 100 * ε ≤ a ∧
    A⁻¹ ≤ N * a ∧ N * a ≤ A ∧ (3 / 2) ^ j * a < R ∧
    |D (readVertex n x 0) none - N * a| ≤ ε ∧ D (firstPoint n x (m * a)) (z 0) ≤ ε ∧
    (∀ r, 0 ≤ r → r ≤ R → |D (z r) x.2.1 - (R - r)| ≤ ε) ∧
    (∀ r t, 0 ≤ r → r ≤ t → t ≤ R → |D (z r) (z t) - (t - r)| ≤ ε) ∧
    ∀ t : ℝ, 0 ≤ t → t ≤ N → (4 / 3) ^ j + 1 ≤ |t - m| → |t - m| * a ≤ R →
      100 * ε < D (firstPoint n x (t * a)) (z (|t - m| * a))

variable {A : ℝ} {k j i : ℕ} {p : Observation}
  {n : ℕ} {x : Input n} {ε : ℝ}

private theorem first_error (hp : MetricBounds p.1)
    (h : Approximates p (graphD n x) (readVertex n x) none x.2.1 ε)
    (hz : dist p.1.1.2 (observe n x).1.1.2 ≤ ε)
    (r : ℝ) (hr : 0 ≤ r) (s : I) :
    |graphD n x (firstPoint n x r) (readVertex n x s) -
      p.1.2 (ray p.1.1.2 r, s)| ≤ 7 * ε := by
  let u := ray p.1.1.2 r
  let v := ray (observe n x).1.1.2 r
  have h₁ : p.1.2 (u, v) ≤ 6 * ε := ray_stability hp hr hz
  have h₂ := hp.2.2.2.1 u v s
  have h₃ := hp.2.2.2.1 v u s
  rw [hp.2.2.1 v u] at h₃
  change |graphD n x (readVertex n x v) (readVertex n x s) - p.1.2 (u, s)| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, abs_le.mp (h.1 v s)]

theorem eventual_rayEvent (hp : MetricBounds p.1)
    (hl : ∀ s t : I, p.1.1.2 s - p.1.1.2 t ≤ p.1.2 (s, t)) (hp₀ : p.2 ≠ 0)
    (h : p ∈ awayRay A k j i)
    {m : ℕ → ℕ} {x : ∀ r, Input (m r)} (hm : Tendsto m atTop atTop)
    (hx : Tendsto (fun r => observe (m r) (x r)) atTop (𝓝 p)) :
    ∀ᶠ r in atTop, rayEvent A k j i (m r) (x r) := by
  obtain ⟨⟨h₀, h₁, hi, hi', a, ha, he, y, hy, hmark, hgeo, hmiss⟩, hfar⟩ := h
  let b := ((i + 1 : ℕ) : ℝ) * a
  have hb : 0 ≤ b := by unfold b; positivity
  have hb' : b ≤ depth p.1.1.2 := by
    apply le_trans _ he.le
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.succ_le_succ ((Nat.le_add_right _ _).trans hi'.le))) ha.le
  have hd : p.1.2 (0, y 0) = ((i : ℝ) + 1) * a := by
    rw [hy]
    have ht := (hp.2.2.2.2 _ _).trans (ray_cost (le_refl 0) hb hb')
    rw [ray_zero] at ht
    have hg := hl 0 (ray p.1.1.2 b)
    rw [ray_read hb hb'] at hg
    change p.1.2 (0, ray p.1.1.2 b) = _
    rw [show ((i : ℝ) + 1) * a = b by unfold b; push_cast; rfl]
    linarith only [ht, hg]
  let R := p.1.2 (y 0, p.2)
  have hR : (3 / 2) ^ j * a < R :=
    far_arm hp ha (by rw [← he, Nat.cast_add, Nat.cast_one]) hfar (y 0) hd
  obtain ⟨δ, hδ, hgap⟩ := positive_gap hp ha he hgeo hmiss
  let ε := min (a / 1000) (δ / 1000)
  have hε : 0 < ε := by unfold ε; positivity
  have hε' : ε ≤ a / 1000 := min_le_left _ _
  have hδ' : ε ≤ δ / 1000 := min_le_right _ _
  have ht := markScale_tendsto.comp ((tendsto_add_atTop_nat 1).comp hm)
  have hz := hx.fst_nhds.fst_nhds.snd_nhds
  filter_upwards [eventual_approximation hm hx hp₀ ε hε, ht.eventually (gt_mem_nhds hε),
    Metric.tendsto_nhds.mp hz ε hε] with r hr ht' hz'
  have hf := first_error hp hr ((dist_comm _ _).trans_le hz'.le)
  refine ⟨hi, hi', readVertex (m r) (x r) ∘ y, a, R, 7 * ε, ha,
    ht'.le.trans (by linarith only [hε]), by linarith only [hε', ha], h₀.trans_eq he.symm,
    he.trans_le h₁, hR, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he]
    exact (hr.2.2 0).trans (by linarith only [hε])
  · have hg := hf b hb (y 0)
    rw [show ray p.1.1.2 b = y 0 from hy.symm, hp.2.1, sub_zero] at hg
    exact (le_abs_self _).trans hg
  · intro u hu hu'
    rw [show R - u = _ from (hmark _ hu hu').symm]
    exact (hr.2.1 _).trans (by linarith only [hε])
  · intro u v hu huv hv
    rw [← hgeo u v hu huv hv]
    exact (hr.1 _ _).trans (by linarith only [hε])
  intro t ht₀ htN htL htR
  simp only [Function.comp_apply]
  linarith only [hδ, hδ', hgap t ht₀ htN htL htR,
    (abs_le.mp (hf (t * a) (mul_nonneg ht₀ ha.le)
      (y (|t - ((i + 1 : ℕ) : ℝ)| * a)))).1]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
