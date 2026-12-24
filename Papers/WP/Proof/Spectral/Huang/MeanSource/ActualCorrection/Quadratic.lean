import Papers.WP.Proof.External.Classical.HuangActualCuspQuadratic
import Papers.WP.Proof.Spectral.Huang.Mean.CriticalCorrectionLimits

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualMeanCorrection
open WP.External CriticalCountProof CriticalMeanProof Real Filter Polynomial
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open scoped _root_.Topology

/-- Exact binomial interpolation of the literal actual first inverse-genus
coefficient. The three W values are existing actual interpolation expressions,
not original selected coefficients. All n>=0 are retained. -/
theorem actual_source_first_correction_quadratic {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered) (n : ℕ) (f : HuangTestSpace) :
    firstCorrection G H A n f=correctionW0 G H A f+(n:ℝ)*correctionW1 G H A f+
      (Nat.choose n 2:ℝ)*correctionW2 G H A f := by
  obtain ⟨p,hp,hvalues⟩ := Classical.actual_source_first_correction_polynomiality G H A B W D f
  have h : ∃ x y z : ℝ, ∀ n : ℕ,
      firstCorrection G H A n f=x+(n:ℝ)*y+(Nat.choose n 2:ℝ)*z := by
    refine ⟨p.coeff 0,p.coeff 1+p.coeff 2,2*p.coeff 2,?_⟩
    intro n
    change huangCanonicalCoefficients G H A 1 n f=_
    rw [←hvalues n,p.eval_eq_sum_range' (n:=3) (by omega) (n:ℝ),Nat.cast_choose_two]
    norm_num [Finset.sum_range_succ]
    ring
  obtain ⟨x,y,z,h⟩ := h
  simp only [correctionW0,correctionW1,correctionW2]
  rw [h n,h 1,h 2,h 3]
  norm_num
  ring

/-- True own varying-test limit from the exact actual binomial identity.
No positivity of c, all-index genus bound or truncated spectral premise is
introduced. Every finite initial prefix is allowed. -/
theorem actual_source_varying_correction_limit {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (g n : ℕ→ℕ) (c : ℝ) (hg : Tendsto g atTop atTop)
    (hc : Tendsto (fun i=>(n i:ℝ)/sqrt (g i:ℝ)) atTop (𝓝 c))
    (f : ℕ→HuangTestSpace) (v0 v1 v2 : ℝ)
    (h0 : Tendsto (fun i=>correctionW0 G H A (f i)) atTop (𝓝 v0))
    (h1 : Tendsto (fun i=>correctionW1 G H A (f i)) atTop (𝓝 v1))
    (h2 : Tendsto (fun i=>correctionW2 G H A (f i)) atTop (𝓝 v2)) :
    Tendsto (fun i=>firstCorrection G H A (n i) (f i)/(g i:ℝ)) atTop
      (𝓝 (c^2/2*v2)) := by
  have hr := cusp_quadratic_ratios g n c hg hc
  have hi : Tendsto (fun i : ℕ=>1/(g i:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp hg : Tendsto (fun i : ℕ=>(g i:ℝ)) atTop atTop)
  have h := ((hi.mul h0).add (hr.1.mul h1)).add (hr.2.mul h2)
  convert h using 1
  · funext i
    rw [actual_source_first_correction_quadratic G H A B W D (n i) (f i)]
    ring
  · ring

end WP.V5.Spectral.ActualMeanCorrection
