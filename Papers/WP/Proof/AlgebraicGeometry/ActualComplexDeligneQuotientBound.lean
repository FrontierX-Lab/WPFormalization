import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameQuotient
/-! A logarithmic bound along points off both divisors rules out a zero or pole. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

open Metric

variable {hr : 2 < 2 * g + n} {P : Pieces Y d} {Q : Pieces Z e}
    {F : Projection (stableSystem hr) Q P} {C : StableMarkedCurveFamily k g n}


open Moving Moving.FibreIntegral Moving.FibreIntegral.Relative

variable [∀ i, LocallyOfFiniteType (Z i).ground]
    {l : Fin (n + 1)} {B : Q.Pairs} (m : Hermitian.Metric (line B l))

variable {i : Index Z} {a b : Model e → ℂ} {y : Model e}

theorem quotientLog_bound (hy : y ∈ (Q i).coordinates.domain)
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y) (hn : a y ≠ 0 ∨ b y ≠ 0)
    {r : ℝ} (hf : ∃ᶠ z in 𝓝 y, a z ≠ 0 ∧ b z ≠ 0 ∧ ‖quotientLog m i a b z‖ < r) :
    InFrame m i (quotientLog m i a b) y ∧ ‖quotientLog m i a b y‖ ≤ r := by
  have hc := (log_smooth m hy).continuousAt
  have ha' : a y ≠ 0 := by
    intro h
    have h' := hn.resolve_left (not_not.mpr h)
    obtain ⟨s, hs⟩ := exists_gt (logMetric m i y)
    obtain ⟨z, ⟨h₁, h₂, h₃⟩, hz, ht⟩ := (hf.and_eventually
      ((hc.eventually (gt_mem_nhds hs)).and
        (small_quotient_log ha.continuousAt hb.continuousAt h h' (-r - s)))).exists
    rw [quotientLog, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), Real.norm_eq_abs, abs_lt] at h₃
    change logMetric m i z < s at hz
    linarith [ht h₁ h₂]
  have hb' : b y ≠ 0 := by
    intro h
    obtain ⟨s, hs⟩ := exists_lt (logMetric m i y)
    obtain ⟨z, ⟨h₁, h₂, h₃⟩, hz, ht⟩ := (hf.and_eventually
      ((hc.eventually (lt_mem_nhds hs)).and
        (small_quotient_log hb.continuousAt ha.continuousAt h ha' (s - r)))).exists
    rw [quotientLog, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), Real.norm_eq_abs, abs_lt,
      ← inv_div (b z) (a z), Complex.normSq_inv, Real.log_inv] at h₃
    change s < logMetric m i z at hz
    linarith [ht h₂ h₁]
  have hi := quotientLog_regular m hy ha hb ha' hb'
  refine ⟨hi, le_of_not_gt fun h => ?_⟩
  obtain ⟨z, hz, he⟩ := (hf.and_eventually
    (hi.smooth.continuousAt.norm.eventually (lt_mem_nhds h))).exists
  exact hz.2.2.not_ge (le_of_lt he)

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
