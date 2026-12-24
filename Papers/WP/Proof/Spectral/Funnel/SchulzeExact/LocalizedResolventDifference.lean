import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalizedTraceContinuity
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! Exact resolvent comparison on the partial differential graph and the
mixed cutoff trace for varying Hilbert–Schmidt localizations. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- No separate operator domain is used in the two resolvents. The right
inverse at `w` and the left inverse at `z` give the exact resolvent identity. -/
theorem partial_resolvent_difference (A : H →ₗ.[ℂ] H) (z w : ℂ) (R S : H →L[ℂ] H)
    (hR : ∀ v : A.domain, R (A v - z • (v : H)) = (v : H))
    (hS : ∀ f, ∃ h : S f ∈ A.domain, A ⟨S f,h⟩ - w • S f = f) :
    R - S = (z - w) • R.comp S := by
  ext f
  obtain ⟨hv,hf⟩ := hS f
  let v : A.domain := ⟨S f,hv⟩
  have hShift : A v - z • (v : H) = f - (z - w) • (v : H) := by
    change A v - w • (v : H) = f at hf
    rw [← hf,sub_smul]
    abel
  have hEq := hR v
  rw [hShift,map_sub,map_smul] at hEq
  change R f - (v : H) = (z - w) • R (v : H)
  calc
    _ = R f - (R f - (z - w) • R (v : H)) := congrArg (fun t : H => R f - t) hEq.symm
    _ = _ := by abel

variable [CompleteSpace H] in
/-- The localized difference of the two genuine resolvents has the same
negative-parameter localization on both sides. This places the two
Hilbert–Schmidt factors at the fixed real resolvent parameter. -/
theorem localized_partial_resolvent_difference_sandwich (A : H →ₗ.[ℂ] H)
    (z w : ℂ) (R S χ : H →L[ℂ] H) (hSadj : S.adjoint = S) (hχadj : χ.adjoint = χ)
    (hRLeft : ∀ v : A.domain, R (A v - z • (v : H)) = (v : H))
    (hSLeft : ∀ v : A.domain, S (A v - w • (v : H)) = (v : H))
    (hRRight : ∀ f, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - z • R f = f)
    (hSRight : ∀ f, ∃ h : S f ∈ A.domain, A ⟨S f,h⟩ - w • S f = f) (u : H) :
    χ (R (χ u) - S (χ u)) = (z - w) • (S.comp χ).adjoint
      (S (χ u) + (z - w) • R (S (χ u))) := by
  let v := χ u
  have hForward : R v - S v = (z - w) • R (S v) :=
    congrArg (fun T : H →L[ℂ] H => T v) (partial_resolvent_difference A z w R S hRLeft hSRight)
  have hBack : S v - R v = (w - z) • S (R v) :=
    congrArg (fun T : H →L[ℂ] H => T v) (partial_resolvent_difference A w z S R hSLeft hRRight)
  have hReverse : R v - S v = (z - w) • S (R v) := by
    have h := congrArg Neg.neg hBack
    rw [neg_sub,show w - z = -(z - w) by ring,neg_smul,neg_neg] at h
    exact h
  have hR : R v = S v + (z - w) • R (S v) := by
    rw [← hForward]
    abel
  change χ (R v - S v) = (z - w) • (S.comp χ).adjoint (S v + (z - w) • R (S v))
  rw [hReverse,map_smul,hR,ContinuousLinearMap.adjoint_comp,hSadj,hχadj]
  rfl

variable {I X : Type*} [TopologicalSpace X]

/-- A uniform bound on the middle factors extends their strong continuity
to translated fixed test vectors. -/
theorem continuousOn_strong_apply_variable (U : Set X) (A : X → H →L[ℂ] H)
    (v : X → H) (M : ℝ) (hBound : ∀ p ∈ U, ‖A p‖ ≤ M)
    (hA : ∀ y, ContinuousOn (fun p => A p y) U) (hv : ContinuousOn v U) :
    ContinuousOn (fun p => A p (v p)) U := by
  intro p hp
  have hFixed := (hA (v p) p hp).tendsto
  have hDiff : Tendsto (fun q => A q (v q - v p)) (𝓝[U] p) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    · filter_upwards [self_mem_nhdsWithin] with q hq
      exact ((A q).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBound q hq) (norm_nonneg _))
    · simpa only [sub_self,norm_zero,mul_zero] using
        (((hv p hp).tendsto.sub_const (v p)).norm.const_mul M)
  change Tendsto (fun q => A q (v q)) (𝓝[U] p) (𝓝 (A p (v p)))
  convert hDiff.add hFixed using 1
  · funext q
    rw [map_sub,sub_add_cancel]
  · rw [zero_add]

variable [CompleteSpace H]

/-- Mixed local traces are continuous for a varying localization when
each original diagonal vector is continuous and their squared norms share
a single absolutely summable majorant. The same two bounds permit the
negative-parameter local resolvent to vary through the pinching limit. -/
theorem varying_localized_trace_continuousOn (U : Set X) (basis : HilbertBasis I ℂ H)
    (S A : X → H →L[ℂ] H) (M : ℝ) (hM : 0 ≤ M) (b : I → ℝ)
    (hb : Summable b) (hSBound : ∀ k p, p ∈ U → ‖S p (basis k)‖ ^ 2 ≤ b k)
    (hS : ∀ k, ContinuousOn (fun p => S p (basis k)) U)
    (hBound : ∀ p ∈ U, ‖A p‖ ≤ M) (hA : ∀ v, ContinuousOn (fun p => A p v) U) :
    ContinuousOn (fun p => ∑' k, inner ℂ (basis k) ((S p).adjoint (A p (S p (basis k))))) U := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f (k : I) (p : U) := inner ℂ (S p.val (basis k)) (A p.val (S p.val (basis k)))
  have hC (k : I) : Continuous (f k) := by
    apply (continuousOn_iff_continuous_domRestrict.mp (hS k)).inner
    exact continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_strong_apply_variable U A _ M hBound hA (hS k))
  have hDom (k : I) (p : U) : ‖f k p‖ ≤ M * b k := by
    calc
      _ ≤ ‖S p.val (basis k)‖ * ‖A p.val (S p.val (basis k))‖ := norm_inner_le_norm _ _
      _ ≤ ‖S p.val (basis k)‖ * (M * ‖S p.val (basis k)‖) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact ((A p.val).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hBound p.val p.property) (norm_nonneg _))
      _ = M * ‖S p.val (basis k)‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hSBound k p.val p.property) hM
  change Continuous (fun p : U => ∑' k,
    inner ℂ (basis k) ((S p.val).adjoint (A p.val (S p.val (basis k)))))
  simpa only [ContinuousLinearMap.adjoint_inner_right,f] using
    continuous_tsum hC (hb.mul_left M) hDom

/-- Strong convergence at the two parameters and one summable diagonal
majorant for the real-parameter cutoffs suffice for the true localized
resolvent difference trace. Both inverse identities are on the specified
original partial graphs. -/
theorem localized_resolvent_trace_continuousOn (U : Set X) (basis : HilbertBasis I ℂ H)
    (A : X → H →ₗ.[ℂ] H) (z : X → ℂ) (w : ℂ) (R S χ : X → H →L[ℂ] H)
    (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C) (hz : ContinuousOn z U)
    (hRBound : ∀ p ∈ U, ‖R p‖ ≤ M) (hShiftBound : ∀ p ∈ U, ‖z p - w‖ ≤ C)
    (hRCont : ∀ v, ContinuousOn (fun p => R p v) U)
    (hSadj : ∀ p ∈ U, (S p).adjoint = S p) (hχadj : ∀ p ∈ U, (χ p).adjoint = χ p)
    (hRLeft : ∀ p ∈ U, ∀ v : (A p).domain, R p (A p v - z p • (v : H)) = (v : H))
    (hSLeft : ∀ p ∈ U, ∀ v : (A p).domain, S p (A p v - w • (v : H)) = (v : H))
    (hRRight : ∀ p ∈ U, ∀ f, ∃ h : R p f ∈ (A p).domain,
      A p ⟨R p f,h⟩ - z p • R p f = f)
    (hSRight : ∀ p ∈ U, ∀ f, ∃ h : S p f ∈ (A p).domain,
      A p ⟨S p f,h⟩ - w • S p f = f)
    (b : I → ℝ) (hb : Summable b) (hLocBound : ∀ k p, p ∈ U → ‖S p (χ p (basis k))‖ ^ 2 ≤ b k)
    (hLoc : ∀ k, ContinuousOn (fun p => S p (χ p (basis k))) U) :
    ContinuousOn (fun p => ∑' k, inner ℂ (basis k)
      (χ p (R p (χ p (basis k)) - S p (χ p (basis k))))) U := by
  let L (p : X) := (S p).comp (χ p)
  let B (p : X) := ContinuousLinearMap.id ℂ H + (z p - w) • R p
  have hB (p : X) (hp : p ∈ U) : ‖B p‖ ≤ 1 + C * M := by
    calc
      _ ≤ ‖ContinuousLinearMap.id ℂ H‖ + ‖(z p - w) • R p‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul]
        exact add_le_add ContinuousLinearMap.norm_id_le
          (mul_le_mul (hShiftBound p hp) (hRBound p hp) (norm_nonneg _) hC)
  have hShiftCont : ContinuousOn (fun p => z p - w) U := hz.sub continuousOn_const
  have hBCont (v : H) : ContinuousOn (fun p => B p v) U :=
    continuousOn_const.add (hShiftCont.smul (hRCont v))
  have hTrace := varying_localized_trace_continuousOn U basis L B (1 + C * M)
    (by positivity) b hb hLocBound hLoc hB hBCont
  refine ContinuousOn.congr (hShiftCont.mul hTrace) ?_
  intro p hp
  change (∑' k, inner ℂ (basis k) (χ p (R p (χ p (basis k)) - S p (χ p (basis k))))) =
    (z p - w) * ∑' k, inner ℂ (basis k) ((L p).adjoint (B p (L p (basis k))))
  rw [← tsum_mul_left]
  apply tsum_congr
  intro k
  rw [localized_partial_resolvent_difference_sandwich (A p) (z p) w (R p) (S p) (χ p)
    (hSadj p hp) (hχadj p hp) (hRLeft p hp) (hSLeft p hp) (hRRight p hp) (hSRight p hp),
    inner_smul_right]
  rfl

end WP.V5.Spectral.SchulzeExact
