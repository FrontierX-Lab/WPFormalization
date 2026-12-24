import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetFrameCut
/-! Quotients of two analytic local equations in a Hermitian frame. -/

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

def quotientLog (i : Index Z) (a b : Model e → ℂ) (y : Model e) : ℝ :=
  if a y = 0 ∨ b y = 0 then 0 else
    logMetric m i y + Real.log (Complex.normSq (a y / b y))

variable {i : Index Z} {a b : Model e → ℂ} {y : Model e}

theorem quotientLog_regular (hy : y ∈ (Q i).coordinates.domain)
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y) (ha' : a y ≠ 0) (hb' : b y ≠ 0) :
    InFrame m i (quotientLog m i a b) y := by
  refine ⟨hy, a / b, ha.div hb hb', div_ne_zero ha' hb', ?_⟩
  filter_upwards [ha.continuousAt.eventually_ne ha', hb.continuousAt.eventually_ne hb']
    with z h₁ h₂
  simp only [quotientLog, ite_eq_right (not_or.mpr ⟨h₁, h₂⟩), Pi.div_apply]

omit [∀ i, LocallyOfFiniteType (Z i).ground] in
theorem small_quotient_log (ha : ContinuousAt a y) (hb : ContinuousAt b y)
    (ha' : a y = 0) (hb' : b y ≠ 0) (r : ℝ) :
    ∀ᶠ z in 𝓝 y, a z ≠ 0 → b z ≠ 0 → Real.log (Complex.normSq (a z / b z)) < r := by
  have hc : ContinuousAt (fun z => Complex.normSq (a z / b z)) y :=
    Complex.continuous_normSq.continuousAt.comp (ha.div hb hb')
  have hl : Complex.normSq (a y / b y) < Real.exp r := by
    simpa only [ha', zero_div, Complex.normSq_zero] using Real.exp_pos r
  filter_upwards [hc.eventually (gt_mem_nhds hl)] with z hz h₁ h₂
  exact (Real.log_lt_iff_lt_exp (Complex.normSq_pos.mpr (div_ne_zero h₁ h₂))).mpr hz

theorem quotientLog_singular (hy : y ∈ (Q i).coordinates.domain)
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y)
    (h : (a y = 0 ∧ b y ≠ 0) ∨ (b y = 0 ∧ a y ≠ 0)) :
    Escapes (quotientLog m i a b) y := by
  intro r
  have hc := (log_smooth m hy).continuousAt
  rcases h with ⟨ha', hb'⟩|⟨hb', ha'⟩
  · obtain ⟨s, hs⟩ := exists_gt (logMetric m i y)
    filter_upwards [hc.eventually (gt_mem_nhds hs),
      small_quotient_log ha.continuousAt hb.continuousAt ha' hb' (-r - s)] with z hz ht
    unfold quotientLog
    split
    · exact Or.inl rfl
    next hn =>
      obtain ⟨h₁, h₂⟩ := not_or.mp hn
      right
      rw [Real.norm_eq_abs]
      apply lt_of_lt_of_le _ (neg_le_abs _)
      linarith [ht h₁ h₂]
  · obtain ⟨s, hs⟩ := exists_lt (logMetric m i y)
    filter_upwards [hc.eventually (lt_mem_nhds hs),
      small_quotient_log hb.continuousAt ha.continuousAt hb' ha' (s - r)] with z hz ht
    unfold quotientLog
    split
    · exact Or.inl rfl
    next hn =>
      obtain ⟨h₁, h₂⟩ := not_or.mp hn
      right
      apply lt_of_lt_of_le _ (Real.le_norm_self _)
      rw [← inv_div (b z) (a z), Complex.normSq_inv, Real.log_inv]
      linarith [ht h₂ h₁]

theorem quotientLog_germ (hy : y ∈ (Q i).coordinates.domain)
    (ha : AnalyticAt ℂ a y) (hb : AnalyticAt ℂ b y) (h : a y ≠ 0 ∨ b y ≠ 0) :
    InFrame m i (quotientLog m i a b) y ∨ Escapes (quotientLog m i a b) y := by
  by_cases h₁ : a y = 0
  · exact Or.inr (quotientLog_singular m hy ha hb (Or.inl ⟨h₁, h.resolve_left (not_not.mpr h₁)⟩))
  by_cases h₂ : b y = 0
  · exact Or.inr (quotientLog_singular m hy ha hb (Or.inr ⟨h₂, h₁⟩))
  exact Or.inl (quotientLog_regular m hy ha hb h₁ h₂)

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
