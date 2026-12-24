import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LocalizedResolventDifference

/-! The compact-chart trace varies continuously even on changing actual
quotients. Only the measured chart is shared across the parameters. -/

noncomputable section
set_option autoImplicit false

open Set Filter InnerProductSpace
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The true chart readout is rectangular. The two negative-parameter
factors of its chart resolvent difference nevertheless remain adjoints
on the same actual quotient Hilbert space. -/
theorem rectangular_localized_resolvent_sandwich {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →ₗ.[ℂ] H) (z w : ℂ) (R S : H →L[ℂ] H) (U : H →L[ℂ] K)
    (hSadj : S.adjoint = S)
    (hRLeft : ∀ v : A.domain, R (A v - z • (v : H)) = (v : H))
    (hSLeft : ∀ v : A.domain, S (A v - w • (v : H)) = (v : H))
    (hRRight : ∀ f, ∃ h : R f ∈ A.domain, A ⟨R f,h⟩ - z • R f = f)
    (hSRight : ∀ f, ∃ h : S f ∈ A.domain, A ⟨S f,h⟩ - w • S f = f) (u : K) :
    let V := S.comp U.adjoint
    U (R (U.adjoint u) - S (U.adjoint u)) =
      (z - w) • V.adjoint (V u + (z - w) • R (V u)) := by
  let v := U.adjoint u
  let W := S.comp U.adjoint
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
  change U (R v - S v) = (z - w) • W.adjoint (S v + (z - w) • R (S v))
  rw [hReverse,map_smul,hR,ContinuousLinearMap.adjoint_comp,hSadj,
    ContinuousLinearMap.adjoint_adjoint]
  rfl

/-- Continuity of the original chart-observed resolvents suffices for
the actual trace. Their diagonal entries use one common summable majorant
from the negative-parameter chart restriction, even across pinching. -/
theorem varying_rectangular_resolvent_trace_continuousOn {I X : Type*} [TopologicalSpace X]
    {H : X → Type*} [∀ p, NormedAddCommGroup (H p)] [∀ p, InnerProductSpace ℂ (H p)]
    [∀ p, CompleteSpace (H p)] (B : Set X) (basis : HilbertBasis I ℂ K)
    (A : ∀ p, H p →ₗ.[ℂ] H p) (z : X → ℂ) (w : ℂ)
    (R S : ∀ p, H p →L[ℂ] H p) (U : ∀ p, H p →L[ℂ] K)
    (M C : ℝ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hRBound : ∀ p ∈ B, ‖R p‖ ≤ M) (hShiftBound : ∀ p ∈ B, ‖z p - w‖ ≤ C)
    (hSadj : ∀ p ∈ B, (S p).adjoint = S p)
    (hRLeft : ∀ p ∈ B, ∀ v : (A p).domain, R p (A p v - z p • (v : H p)) = (v : H p))
    (hSLeft : ∀ p ∈ B, ∀ v : (A p).domain, S p (A p v - w • (v : H p)) = (v : H p))
    (hRRight : ∀ p ∈ B, ∀ f, ∃ h : R p f ∈ (A p).domain,
      A p ⟨R p f,h⟩ - z p • R p f = f)
    (hSRight : ∀ p ∈ B, ∀ f, ∃ h : S p f ∈ (A p).domain,
      A p ⟨S p f,h⟩ - w • S p f = f)
    (hRCont : ∀ v : K, ContinuousOn (fun p => U p (R p ((U p).adjoint v))) B)
    (hSCont : ∀ v : K, ContinuousOn (fun p => U p (S p ((U p).adjoint v))) B)
    (b : I → ℝ) (hb : Summable b)
    (hLoc : ∀ k p, p ∈ B → ‖S p ((U p).adjoint (basis k))‖ ^ 2 ≤ b k) :
    ContinuousOn (fun p => ∑' k, inner ℂ (basis k)
      (U p (R p ((U p).adjoint (basis k)) - S p ((U p).adjoint (basis k))))) B := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let F (k : I) (p : B) := inner ℂ (basis k)
    (U p.val (R p.val ((U p.val).adjoint (basis k)) - S p.val ((U p.val).adjoint (basis k))))
  have hCont (k : I) : Continuous (F k) := by
    have hR : Continuous (fun p : B => U p.val (R p.val ((U p.val).adjoint (basis k)))) :=
      continuousOn_iff_continuous_domRestrict.mp (hRCont (basis k))
    have hS : Continuous (fun p : B => U p.val (S p.val ((U p.val).adjoint (basis k)))) :=
      continuousOn_iff_continuous_domRestrict.mp (hSCont (basis k))
    simpa only [F,map_sub,Pi.sub_apply] using continuous_const.inner (hR.sub hS)
  have hDom (k : I) (q : B) : ‖F k q‖ ≤ (C * (1 + C * M)) * b k := by
    let p := q.val
    let v := S p ((U p).adjoint (basis k))
    have hMid : ‖v + (z p - w) • R p v‖ ≤ (1 + C * M) * ‖v‖ := by
      have hR : ‖R p v‖ ≤ M * ‖v‖ := ((R p).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hRBound p q.property) (norm_nonneg _))
      calc
        _ ≤ ‖v‖ + ‖z p - w‖ * ‖R p v‖ := by
          rw [← norm_smul]
          exact norm_add_le _ _
        _ ≤ ‖v‖ + C * (M * ‖v‖) := add_le_add le_rfl
          (mul_le_mul (hShiftBound p q.property) hR (norm_nonneg _) hC)
        _ = _ := by ring
    change ‖inner ℂ (basis k)
      (U p (R p ((U p).adjoint (basis k)) - S p ((U p).adjoint (basis k))))‖ ≤ _
    rw [rectangular_localized_resolvent_sandwich (A p) (z p) w (R p) (S p) (U p)
      (hSadj p q.property) (hRLeft p q.property) (hSLeft p q.property) (hRRight p q.property)
      (hSRight p q.property),inner_smul_right,ContinuousLinearMap.adjoint_inner_right,norm_mul]
    calc
      _ ≤ C * (‖v‖ * ‖v + (z p - w) • R p v‖) :=
        mul_le_mul (hShiftBound p q.property) (norm_inner_le_norm _ _) (norm_nonneg _) hC
      _ ≤ C * (‖v‖ * ((1 + C * M) * ‖v‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMid (norm_nonneg _)) hC
      _ = (C * (1 + C * M)) * ‖v‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hLoc k p q.property) (by positivity)
  exact continuous_tsum hCont (hb.mul_left _) hDom

end WP.V5.Spectral.SchulzeExact
