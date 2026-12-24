import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeGreenDiagonalCancellation
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.ExponentialSublevelMass
import Papers.WP.Proof.Geometry.NativePrimitiveCount.BallPacking
import Papers.WP.Proof.Geometry.HyperbolicDirichletGeometry
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Absolute, locally uniform periodization of the original Green
difference, including the removed diagonal singularity. -/

noncomputable section
set_option autoImplicit false

open Set Metric Filter
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Spectral.SchulzeExact

private theorem free_green_exp_bound (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ Real.log 4,
      ‖freeHyperbolicGreenProfile (s : ℂ) r‖ ≤ C * Real.exp (-s*r) := by
  obtain ⟨B,hB,hD⟩ := free_hyperbolic_green_density_and_flux_tail s hs
  refine ⟨4*B,by positivity,?_⟩
  intro r hr
  have hE : 4 ≤ Real.exp r := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 4)] using Real.exp_le_exp.mpr hr
  have hr0 : 0 < r := (Real.log_pos (by norm_num)).trans_le hr
  have hE' : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr0.le)
  have hSinh : Real.exp r / 4 ≤ Real.sinh r := by rw [Real.sinh_eq]; linarith
  have hD' := (hD r hr).1
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    ((Real.sinh_nonneg_iff.mpr hr0.le))] at hD'
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.exp r / 4)
  calc
    _ ≤ Real.sinh r * ‖freeHyperbolicGreenProfile (s : ℂ) r‖ :=
      mul_le_mul_of_nonneg_right hSinh (norm_nonneg _)
    _ ≤ B * Real.exp ((1-s)*r) := hD'
    _ = (Real.exp r / 4) * (4*B * Real.exp (-s*r)) := by
      rw [show (1-s)*r = r + (-s*r) by ring,Real.exp_add]
      ring

/-- Initial Green profiles decay at their own absolute exponent on the
physical radial ray. -/
theorem free_hyperbolic_green_exp_bound (s : ℝ) (hs : 1 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ≥ Real.log 4,
      ‖freeHyperbolicGreenProfile (s : ℂ) r‖ ≤ C * Real.exp (-s*r) :=
  free_green_exp_bound s hs

/-- The original discrete orbit has finite exponential displacement mass
strictly above the geometric counting exponent. -/
theorem actual_deck_displacement_exponential_mass (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (o : ℍ) (a : ℝ) (ha : 1 < a) :
    Summable (fun g : Γ => Real.exp (-a * dist o (g • o))) := by
  let ρ := displacementGap Γ o / 2
  have hρ : 0 < ρ := half_pos (displacementGap_pos Γ o)
  have hSep (g : Γ) (hg : g ≠ 1) : 2 * ρ ≤ dist o ((g : SL(2, ℝ)) • o) := by
    have h := displacementGap_le_mover Γ o g hg
    change _ ≤ dist o (g • o)
    linarith only [h,show 2 * ρ = displacementGap Γ o by dsimp only [ρ]; ring]
  refine (exponential_mass_of_sublevel_count (fun g : Γ => dist o (g • o))
    (fun _ => dist_nonneg) (Real.exp ρ / (Real.cosh ρ - 1)) a ha ?_).1
  intro R hR
  exact ⟨FreeLoops.finite_bounded_deck_displacement Γ o R,
    FreeLoops.bounded_deck_displacement_card Γ o ρ R hρ hR.le hSep⟩

/-- The individual original Green sums are absolutely convergent on
the initial real line, including their totalized values at coincident lifts. -/
theorem actual_free_green_lift_abs_summable (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s : ℝ) (hs : 1 < s) (z w : ℍ) :
    Summable (fun g : Γ => ‖freeHyperbolicGreenProfile (s : ℂ) (dist z (g • w))‖) := by
  classical
  let o := UpperHalfPlane.I
  let D := dist o z + dist w o
  let d (g : Γ) := dist o (g • o)
  let r (g : Γ) := dist z (g • w)
  let Cut := D + Real.log 4
  let F (g : Γ) := ‖freeHyperbolicGreenProfile (s : ℂ) (r g)‖
  let e (g : Γ) := if d g ≤ Cut then F g else 0
  obtain ⟨C,hC,hTail⟩ := free_green_exp_bound s hs
  let B := C * Real.exp (s * D)
  have he : (Function.support e).Finite := by
    apply (FreeLoops.finite_bounded_deck_displacement Γ o Cut).subset
    intro g hg
    by_contra h
    exact hg (ite_eq_right h)
  have hSum := (summable_of_hasFiniteSupport he).add
    ((actual_deck_displacement_exponential_mass Γ o s hs).mul_left B)
  apply hSum.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro g
  change F g ≤ e g + B * Real.exp (-s * d g)
  by_cases h : d g ≤ Cut
  · rw [show e g = F g from ite_eq_left h]
    exact le_add_of_nonneg_right (by positivity)
  · have hD : d g ≤ r g + D := by
      have hzw := dist_triangle o z (g • o)
      have hww := dist_triangle z (g • w) (g • o)
      have hIso : dist (g • w) (g • o) = dist w o :=
        (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq _ _
      dsimp only [d,r,D]
      linarith only [hzw,hww,hIso]
    have hR : Real.log 4 ≤ r g := by dsimp only [Cut] at h; linarith
    rw [show e g = 0 from ite_eq_right h,zero_add]
    calc
      _ ≤ C * Real.exp (-s * r g) := hTail _ hR
      _ ≤ C * Real.exp (s*D - s*d g) := by
        apply mul_le_mul_of_nonneg_left _ hC
        apply Real.exp_le_exp.mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr hD) (zero_lt_one.trans hs).le]
      _ = _ := by
        dsimp only [B]
        rw [show s*D - s*d g = s*D + (-s*d g) by ring,Real.exp_add]
        ring

/-- The regularized true deck sum is continuous everywhere on the two
upstairs coordinates and absolutely summable at every pair of lifts. -/
theorem actual_regularized_green_lift_continuous_of_profile (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s w : ℝ) (hs : 1 < s) (hw : 1 < w) (c : ℂ)
    (hP : ContinuousOn (Function.update (fun r : ℝ => freeHyperbolicGreenProfile (s : ℂ) r -
      freeHyperbolicGreenProfile (w : ℂ) r) 0 c) (Ici 0)) :
      let P := Function.update (fun r : ℝ =>
        freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
      Continuous (fun p : ℍ × ℍ => ∑' g : Γ, P (dist p.1 (g • p.2))) ∧
        ∀ p : ℍ × ℍ, Summable (fun g : Γ => ‖P (dist p.1 (g • p.2))‖) := by
  classical
  let P := Function.update (fun r : ℝ =>
    freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
  let F (g : Γ) (p : ℍ × ℍ) := P (dist p.1 (g • p.2))
  let o := UpperHalfPlane.I
  let a := min s w
  let d (g : Γ) := dist o (g • o)
  have ha : 1 < a := lt_min hs hw
  have hd := actual_deck_displacement_exponential_mass Γ o a ha
  obtain ⟨Cs,hCs,hTailS⟩ := free_green_exp_bound s hs
  obtain ⟨Cw,hCw,hTailW⟩ := free_green_exp_bound w hw
  have hTermCont (g : Γ) : Continuous (F g) :=
    hP.comp_continuous (continuous_fst.dist ((continuous_const_smul g).comp continuous_snd))
      (fun _ => dist_nonneg)
  have hCompact (R : ℝ) :
      let K := closedBall o R ×ˢ closedBall o R
      ContinuousOn (fun p : ℍ × ℍ => ∑' g : Γ, F g p) K ∧
        ∀ p ∈ K, Summable (fun g : Γ => ‖F g p‖) := by
    let K := closedBall o R ×ˢ closedBall o R
    let T := 2 * R + Real.log 4
    have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    choose M hM using fun g : Γ => hK.exists_bound_of_continuousOn (hTermCont g).continuousOn
    let e (g : Γ) := if d g ≤ T then max (M g) 0 else 0
    let B := (Cs + Cw) * Real.exp (a * (2*R))
    let U (g : Γ) := e g + B * Real.exp (-a*d g)
    have hSmall : (Function.support e).Finite := by
      apply (FreeLoops.finite_bounded_deck_displacement Γ o T).subset
      intro g hg
      by_contra h
      exact hg (ite_eq_right h)
    have hU : Summable U := (summable_of_hasFiniteSupport hSmall).add (hd.mul_left B)
    have hBound (g : Γ) (p : ℍ × ℍ) (hp : p ∈ K) : ‖F g p‖ ≤ U g := by
      by_cases h : d g ≤ T
      · exact (hM g p hp).trans (by
          dsimp only [U,e]
          rw [ite_eq_left h]
          exact (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity)))
      · let r := dist p.1 (g • p.2)
        have hDist : d g ≤ r + 2 * R := by
          have h1 := dist_triangle o p.1 (g • o)
          have h2 := dist_triangle p.1 (g • p.2) (g • o)
          have h3 : dist (g • p.2) (g • o) = dist p.2 o :=
            (isometry_smul ℍ (g : SL(2, ℝ))).dist_eq _ _
          have hL : dist o p.1 ≤ R := by rw [dist_comm]; exact hp.1
          have hR' : dist p.2 o ≤ R := hp.2
          dsimp only [d,r]
          linarith only [h1,h2,h3,hL,hR']
        have hr : Real.log 4 ≤ r := by dsimp only [T] at h; linarith
        have hr0 : 0 < r := (Real.log_pos (by norm_num)).trans_le hr
        have hPowS : Real.exp (-s*r) ≤ Real.exp (-a*r) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_left s w)) hr0.le]
        have hPowW : Real.exp (-w*r) ≤ Real.exp (-a*r) := by
          apply Real.exp_le_exp.mpr
          nlinarith only [mul_nonneg (sub_nonneg.mpr (min_le_right s w)) hr0.le]
        change ‖P r‖ ≤ _
        rw [show P r = _ from Function.update_of_ne hr0.ne' _ _]
        calc
          _ ≤ ‖freeHyperbolicGreenProfile (s : ℂ) r‖ + ‖freeHyperbolicGreenProfile (w : ℂ) r‖ :=
            norm_sub_le _ _
          _ ≤ Cs * Real.exp (-a*r) + Cw * Real.exp (-a*r) :=
            add_le_add ((hTailS r hr).trans (mul_le_mul_of_nonneg_left hPowS hCs))
              ((hTailW r hr).trans (mul_le_mul_of_nonneg_left hPowW hCw))
          _ = (Cs + Cw) * Real.exp (-a*r) := by ring
          _ ≤ (Cs + Cw) * Real.exp (a * (2*R) - a*d g) := by
            apply mul_le_mul_of_nonneg_left _ (add_nonneg hCs hCw)
            have hProd := mul_nonneg (sub_nonneg.mpr hDist) (zero_lt_one.trans ha).le
            exact Real.exp_le_exp.mpr (by nlinarith only [hProd])
          _ = U g := by
            dsimp only [U,e,B]
            rw [ite_eq_right h,zero_add,show a * (2*R) - a*d g = a*(2*R) + (-a*d g) by ring,
              Real.exp_add]
            ring
    exact ⟨continuousOn_tsum (fun g => (hTermCont g).continuousOn) hU hBound,
      fun p hp => hU.of_nonneg_of_le (fun _ => norm_nonneg _) (fun g => hBound g p hp)⟩
  change Continuous (fun p : ℍ × ℍ => ∑' g : Γ, F g p) ∧
    ∀ p : ℍ × ℍ, Summable (fun g : Γ => ‖F g p‖)
  have hNear (p : ℍ × ℍ) : ∃ R : ℝ,
      closedBall o R ×ˢ closedBall o R ∈ 𝓝 p := by
    let R := max (dist p.1 o) (dist p.2 o) + 1
    have h1 : p.1 ∈ ball o R := mem_ball.mpr ((le_max_left _ _).trans_lt (lt_add_one _))
    have h2 : p.2 ∈ ball o R := mem_ball.mpr ((le_max_right _ _).trans_lt (lt_add_one _))
    refine ⟨R,?_⟩
    exact mem_of_superset ((isOpen_ball.prod isOpen_ball).mem_nhds ⟨h1,h2⟩)
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
  refine ⟨continuous_iff_continuousAt.mpr (fun p => ?_),fun p => ?_⟩ <;>
    obtain ⟨R,hBox⟩ := hNear p
  · exact ((hCompact R).1 p (mem_of_mem_nhds hBox)).continuousAt hBox
  · exact (hCompact R).2 p (mem_of_mem_nhds hBox)

/-- The regularized true deck sum is continuous everywhere on the two
upstairs coordinates and absolutely summable at every pair of lifts. -/
theorem actual_regularized_green_lift_continuous (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (s w : ℝ) (hs : 1 < s) (hw : 1 < w) :
    ∃ c : ℂ,
      let P := Function.update (fun r : ℝ =>
        freeHyperbolicGreenProfile (s : ℂ) r - freeHyperbolicGreenProfile (w : ℂ) r) 0 c
      Continuous (fun p : ℍ × ℍ => ∑' g : Γ, P (dist p.1 (g • p.2))) ∧
        ∀ p : ℍ × ℍ, Summable (fun g : Γ => ‖P (dist p.1 (g • p.2))‖) := by
  obtain ⟨c,hP⟩ := free_green_difference_continuous_diagonal s w hs hw
  exact ⟨c,actual_regularized_green_lift_continuous_of_profile Γ s w hs hw c hP⟩

end WP.V5.Spectral.SchulzeExact
