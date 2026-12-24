import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointMarginals
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeRepointCompatible

/-! The correspondence of clocks has zero limiting distortion and
simultaneously identifies each re-encoded label as a distance difference. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped unitInterval Topology

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint

open SignedPlaneTree OddBridge

variable {m : ℕ → ℕ} {x y : ∀ n, Input (m n)} {p q : Observation}
  {l : Filter ℕ} {u v u' v' : ℕ → I} {s t s' t' : I}

private theorem tendsto_visit
    (hm : Tendsto m l atTop)
    (hp : Tendsto (fun n => observe (m n) (x n)) l (𝓝 p)) :
    Tendsto (fun n => visitTime (Nat.succ_pos (m n)) (x n).1.1 (index (m n) (x n))) l (𝓝 p.2) := by
  let f (n : ℕ) := visitTime (Nat.succ_pos (m n)) (x n).1.1 (index (m n) (x n))
  let a (n : ℕ) := rankTime (m n + 2) (index (m n) (x n))
  have hx : Tendsto (fun n => centeredShapePath (x n).1.1.1) l (𝓝 p.1.1.1) :=
    hp.fst_nhds.fst_nhds.fst_nhds
  have ha : Tendsto a l (𝓝 p.2) := hp.snd_nhds
  have h₁ : Tendsto (fun n => OddBridge.ratio (m n + 1)) l (𝓝 0) :=
    tendsto_ratio.comp ((tendsto_add_atTop_nat 1).comp hm)
  have h₂ : Tendsto (fun n => 1 / (((m n + 1 : ℕ) : ℝ) + 2)) l (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      ((tendsto_add_atTop_nat 2).comp hm)
    refine h.congr (fun n => ?_)
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    ring
  have h₃ := (((h₁.const_mul 2).mul (hx.norm.add (h₁.const_mul 3))).add h₂)
  simp only [mul_zero, zero_mul, zero_add] at h₃
  have hgap : Tendsto (fun n => dist (f n) (a n)) l (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun n => visitTime_gap _ _ _) h₃
  exact ha.congr_dist (by simpa only [dist_comm] using hgap)

variable [l.NeBot]

private theorem agree {a b : ℕ → ℝ} {A B C : ℝ} (hm : Tendsto m l atTop)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
    (he : ∀ᶠ n in l, dist (a n) (b n) ≤ C * scale (m n + 1)) : A = B := by
  have h := (markScale_tendsto.comp ((tendsto_add_atTop_nat 1).comp hm)).const_mul C
  rw [mul_zero] at h
  exact dist_le_zero.mp (le_of_tendsto_of_tendsto (ha.dist hb) h he)

variable (hm : Tendsto m l atTop)
  (hp : Tendsto (fun n => observe (m n) (x n)) l (𝓝 p))
  (hq : Tendsto (fun n => observe (m n) (y n)) l (𝓝 q))
  (hu : Tendsto u l (𝓝 s)) (hv : Tendsto v l (𝓝 t))

include hm hp hq hu hv in
theorem dist_limit (hu' : Tendsto u' l (𝓝 s')) (hv' : Tendsto v' l (𝓝 t'))
    (he : ∀ n, dist ((observe (m n) (x n)).1.2 (u n, u' n))
      ((observe (m n) (y n)).1.2 (v n, v' n)) ≤ 14 * scale (m n + 1)) :
    p.1.2 (s, s') = q.1.2 (t, t') := by
  have h₁ := continuous_eval.continuousAt.tendsto.comp
    (hp.fst_nhds.snd_nhds.prodMk_nhds (hu.prodMk_nhds hu'))
  have h₂ := continuous_eval.continuousAt.tendsto.comp
    (hq.fst_nhds.snd_nhds.prodMk_nhds (hv.prodMk_nhds hv'))
  exact agree hm h₁ h₂ (C := 14) (Eventually.of_forall he)

include hm hp hq hu hv in
theorem profile_limit (h₀ : p.2 ≠ 0) (he : ∀ n, profile (m n) (x n) (y n) (u n) (v n)) :
    q.1.1.2 t - q.1.1.2 0 = p.1.2 (s, p.2) - p.1.2 (0, p.2) := by
  have hz := hq.fst_nhds.fst_nhds.snd_nhds
  have hd := hp.fst_nhds.snd_nhds
  have hw := tendsto_visit hm hp
  have hzero := tendsto_const_nhds (f := l) (x := (0 : I))
  have ha := (continuous_eval.continuousAt.tendsto.comp (hz.prodMk_nhds hv)).sub
    (continuous_eval.continuousAt.tendsto.comp (hz.prodMk_nhds hzero))
  have hb := (continuous_eval.continuousAt.tendsto.comp
    (hd.prodMk_nhds (hu.prodMk_nhds hw))).sub (continuous_eval.continuousAt.tendsto.comp
      (hd.prodMk_nhds (hzero.prodMk_nhds hw)))
  refine agree hm ha hb (C := 16) ?_
  have hne : ∀ᶠ z in 𝓝 p.2, z ≠ 0 :=
    (isOpen_ne_fun continuous_id continuous_const).mem_nhds h₀
  filter_upwards [hp.snd_nhds.eventually hne] with n hn
  have hi : index (m n) (x n) ≠ 0 := by
    intro hi
    apply hn
    change rankTime (m n + 2) (index (m n) (x n)) = 0
    rw [hi]
    exact Subtype.ext (by simp [rankTime])
  exact he n hi

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Mark.Repoint
