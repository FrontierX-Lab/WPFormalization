/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableAmplitudeBoundary
import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The genuine open interior and analytic extensions of the closed stable wedge. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex Metric
open WP.External.PainleveAnalytic
open WP.Analysis.PainleveBorel
open scoped Topology BoundedContinuousFunction

def stableInterior (s : Side) (R : ℝ) : Set ℂ :=
  {z | 0 < z.re ∧ -z.re < sideSign s * z.im ∧ R < ‖z‖}

lemma stableInterior_isOpen (s : Side) (R : ℝ) : IsOpen (stableInterior s R) :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re.neg
      (continuous_const.mul Complex.continuous_im)).inter
        (isOpen_lt continuous_const continuous_norm))

lemma stableInterior_subset (s : Side) (R : ℝ) :
    stableInterior s R ⊆ stableWedge s R := by
  intro z hz
  exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩

lemma stableInterior_horizontal {s : Side} {R : ℝ} {z : ℂ}
    (hz : z ∈ stableInterior s R) {t : ℝ} (ht : 0 ≤ t) :
    z + (t : ℂ) ∈ stableInterior s R := by
  refine ⟨?_, ?_, hz.2.2.trans_le (norm_le_horizontal_add hz.1.le ht)⟩
  · simp only [Complex.add_re, Complex.ofReal_re]
    linarith [hz.1]
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im,
      Complex.ofReal_im, add_zero]
    linarith [hz.2.1]

/-- Outside the actual closed domain this is only an analytic bookkeeping
extension. Every theorem below is restricted back to the genuine domain. -/
def stableExtend {s : Side} {R : ℝ} (A : StableSpace s R) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ stableWedge s R then A ⟨z, hz⟩ else 0

lemma stableExtend_coe {s : Side} {R : ℝ} (A : StableSpace s R)
    (z : WedgePoint s R) : stableExtend A z = A z := by
  simp only [stableExtend, dite_eq_left z.property]

lemma stableExtend_eq_of_mem {s : Side} {R : ℝ} (A : StableSpace s R)
    {z : ℂ} (hz : z ∈ stableWedge s R) : stableExtend A z = A ⟨z, hz⟩ := by
  simp only [stableExtend, dite_eq_left hz]

lemma stableExtend_continuousOn {s : Side} {R : ℝ} (A : StableSpace s R) :
    ContinuousOn (stableExtend A) (stableWedge s R) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : (stableWedge s R).domRestrict (stableExtend A) = (A : WedgePoint s R → ℂ) := by
    funext z
    exact stableExtend_coe A z
  rw [he]
  exact A.continuous

def stableForcingExtend {s : Side} {R : ℝ} (A : StableSpace s R) (z : ℂ) : ℂ :=
  stableNonlinearity s z (stableExtend A z)

lemma stableForcingExtend_analytic {s : Side} {R : ℝ} (hR : 0 < R)
    (hh : AnalyticOnNhd ℂ (actualNativeSolution s) (stableWedge s R))
    (A : StableSpace s R) (hA : AnalyticOnNhd ℂ (stableExtend A) (stableInterior s R)) :
    AnalyticOnNhd ℂ (stableForcingExtend A) (stableInterior s R) := by
  intro z hz
  have hw := stableInterior_subset s R hz
  have h0 := stableWedge_ne_zero hR hw
  have hs := stableWedge_slit hR hw
  have hsqrt : AnalyticAt ℂ Complex.sqrt z :=
    Complex.differentiableOn_sqrt.analyticOnNhd Complex.isOpen_slitPlane z hs
  have hsqrt0 : Complex.sqrt z ≠ 0 := by
    intro he
    have heq : Complex.sqrt z ^ 2 = z := Complex.cpow_nat_inv_pow _ (by norm_num)
    rw [he, zero_pow (by norm_num)] at heq
    exact h0 heq.symm
  have hlin : AnalyticAt ℂ (stableLinearPotential s) z :=
    (hh z hw).sub (analyticAt_const.div
      (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 h0)))
  have hquad : AnalyticAt ℂ (fun w : ℂ => Complex.exp (-w) / (2 * Complex.sqrt w)) z :=
    analyticAt_id.neg.cexp.div (analyticAt_const.mul hsqrt)
      (mul_ne_zero (by norm_num) hsqrt0)
  exact (hlin.mul (hA z hz)).add (hquad.mul ((hA z hz).pow 2))

lemma stableKernel_eq_forcing {s : Side} {R : ℝ} (A : StableSpace s R)
    (z : WedgePoint s R) {t : ℝ} (ht : 0 ≤ t) :
    stableKernel A z t =
      (stableGreenWeight t : ℂ) * stableForcingExtend A ((z : ℂ) + (t : ℂ)) := by
  unfold stableKernel stableForcingExtend
  rw [← horizontalShift_val z ht, stableExtend_coe]

lemma stableExtend_tendstoUniformlyOn {s : Side} {R : ℝ}
    {A : ℕ → StableSpace s R} {B : StableSpace s R}
    (h : Tendsto A atTop (𝓝 B)) :
    TendstoUniformlyOn (fun n => stableExtend (A n)) (stableExtend B)
      atTop (stableWedge s R) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(Metric.tendsto_nhds.mp h) ε hε] with n hn z hz
  rw [stableExtend_eq_of_mem _ hz, stableExtend_eq_of_mem _ hz, dist_eq_norm]
  have hb := (B - A n).norm_coe_le_norm ⟨z, hz⟩
  have he : ‖B - A n‖ = dist (A n) B := by rw [dist_eq_norm, norm_sub_rev]
  rw [he] at hb
  exact hb.trans_lt hn

end WP.Analysis.PainleveSectorStable
