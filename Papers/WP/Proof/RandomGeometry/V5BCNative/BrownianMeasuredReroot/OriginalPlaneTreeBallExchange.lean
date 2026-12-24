import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeBallVertices

/-! Repointing transports the entire ball on one graph. No assumption of
independence between its vertex indicators enters the argument. -/

noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
open SignedPlaneTree

variable {m : ℕ} (hm : 0 < m)
local notation "I" => Fin (m + 2)

private def rankPair : (SignedPlaneTree m × (I × I)) ≃ PairSample m :=
  (Equiv.sigmaEquivProdOfEquiv fun q : SignedPlaneTree m =>
    Equiv.prodCongr (pointIndexEquiv hm q.1).symm (pointIndexEquiv hm q.1).symm).symm

private theorem exchangeCount (x : PairSample m) (r : ℝ) :
    ballCount hm (exchangeEquiv hm x).1.1 none r = ballCount hm x.1.1 x.2.1 r := by
  let y := exchangeEquiv hm x
  obtain ⟨g, _, hv, _⟩ := exchanges_exchange hm x
  let E : x.1.Point ≃ y.1.Point :=
    ⟨send hm g, send hm g.symm, send_inverse hm g, send_right_inverse hm g⟩
  let e := (pointIndexEquiv hm x.1.1).trans (E.trans (pointIndexEquiv hm y.1.1).symm)
  let P := fun i : I =>
    if pointDist hm y.1.1 none (pointIndexEquiv hm y.1.1 i) < r then 1 else (0 : ℕ)
  let Q := fun i : I =>
    if pointDist hm x.1.1 x.2.1 (pointIndexEquiv hm x.1.1 i) < r then 1 else (0 : ℕ)
  have he (i : I) : P (e i) = Q i := by
    unfold P Q pointDist
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    have h : (y.1.graph hm).dist none (E (pointIndexEquiv hm x.1.1 i)) =
        (x.1.graph hm).dist x.2.1 (pointIndexEquiv hm x.1.1 i) := by
      rw [← show send hm g x.2.1 = (none : y.1.Point) from hv]
      exact send_dist hm g _ _
    rw [show (originalPlaneLabelledTreeContour hm y.1.1).contour.successorGraph.dist
      none (E (pointIndexEquiv hm x.1.1 i)) = _ from h]
  have hs := (Equiv.sum_comp e P).symm.trans (Finset.sum_congr rfl fun i _ => he i)
  simpa only [ballCount, ballSet, y, P, Q, ← Finset.sum_filter, Finset.sum_const,
    smul_eq_mul, mul_one]
    using hs

private theorem collapse {A : Type*} [Fintype A] (F : A → I → ℝ) :
    (∑ x : (A × Bool) × (I × I), F x.1.1 x.2.1) =
      (2 * ((m + 2 : ℕ) : ℝ)) * ∑ q : A, ∑ i : I, F q i := by
  simp only [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

theorem ball_exchange (r : ℝ) (f : ℕ → ℝ) :
    (∑ q : PlaneLabelledTree m, ∑ i : I,
      f (ballCount hm q (pointIndexEquiv hm q i) r)) =
      ((m + 2 : ℕ) : ℝ) * (∑ q : PlaneLabelledTree m, f (ballCount hm q none r)) := by
  let e := ((rankPair hm).trans (exchangeEquiv hm)).trans (rankPair hm).symm
  let P (x : SignedPlaneTree m × (I × I)) := f (ballCount hm x.1.1 none r)
  let Q (x : SignedPlaneTree m × (I × I)) :=
    f (ballCount hm x.1.1 (pointIndexEquiv hm x.1.1 x.2.1) r)
  have he (x) : P (e x) = Q x := congrArg f (exchangeCount hm (rankPair hm x) r)
  have hs := (Equiv.sum_comp e P).symm.trans (Finset.sum_congr rfl fun i _ => he i)
  have h₁ : (∑ x, P x) = 2 * ((m + 2 : ℕ) : ℝ) *
      (((m + 2 : ℕ) : ℝ) * ∑ q, f (ballCount hm q none r)) := by
    have h := collapse (m := m) (fun q : PlaneLabelledTree m => fun _ =>
      f (ballCount hm q none r))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at h
    exact h
  have h₂ := collapse (m := m) (fun q : PlaneLabelledTree m => fun i =>
    f (ballCount hm q (pointIndexEquiv hm q i) r))
  exact mul_left_cancel₀ (show (2 : ℝ) * ((m + 2 : ℕ) : ℝ) ≠ 0 by positivity)
    (h₂.symm.trans (hs.symm.trans h₁))

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.Boltzmann
