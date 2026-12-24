import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PositiveLocalPinchingDisplacement
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingSeparatedGreenRows
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Function.L2Space

/-! The same actual compact-to-end rows admit a uniform local proof at
every positive waist, with no near-zero numerical collar restriction. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

private def localAreaDisplacement (ell a b ξ : ℝ) : ℝ :=
  if 0 < b then sameSideCylinderDisplacement ell a b ξ
  else acrossWaistAreaDisplacement ell a (-b) ξ

/-- The exact positive-window Green components have a single scalar and
normal bound over the whole original signed model. -/
theorem positive_local_pinching_green_row_term_bounds (δ L A A₁ B r R M : ℝ)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hA : 0 < A) (hAA : A ≤ A₁) (hB : 0 ≤ B) (hBA : B < A)
    (hr : 1 / 2 < r) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ (z : ℂ) (ell a b θ : ℝ), r ≤ z.re → z.re ≤ R → ‖z‖ ≤ M →
      δ ≤ ell → ell ≤ L → A ≤ a → a ≤ A₁ → b ≤ B → |θ| ≤ 1 → ∀ n : ℤ,
      let σ (x : ℝ) := localAreaDisplacement ell x b ((n : ℝ)+θ)
      ‖freeHyperbolicResolventKernel z (σ a)‖ +
        ‖((deriv σ a : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel z) (σ a)‖ ≤
        C*(1+|b|)^(-r)*(1+(n : ℝ)^2)^(-r) := by
  obtain ⟨c,hc,D,hD,hDisp⟩ := positive_local_pinching_displacement δ L A A₁ B hδ hδL hA hAA hB hBA
  have hc' : 0 < c/3 := by positivity
  obtain ⟨C,hC,hFree⟩ := free_hyperbolic_resolvent_kernel_power_bound r R (c/3) (by linarith) hc'
  let H := C*(c/3)^(-r)
  refine ⟨(1+D*M)*H,(by dsimp only [H]; positivity),?_⟩
  intro z ell a b θ hz hz' hzM he heL ha ha₁ hb hθ n
  dsimp only
  let σ (x : ℝ) := localAreaDisplacement ell x b ((n : ℝ)+θ)
  let V := (1+|b|)^(-r)
  let W := (1+(n : ℝ)^2)^(-r)
  obtain ⟨hL,hN⟩ := hDisp ell a b ((n : ℝ)+θ) he heL ha ha₁ hb
  have hθ₂ : θ^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg θ) zero_le_one).mpr hθ
  have hn : 1+(n : ℝ)^2 ≤ 3*(1+((n : ℝ)+θ)^2) := by
    nlinarith only [hθ₂,sq_nonneg ((n : ℝ)+2*θ),sq_nonneg ((n : ℝ)+θ)]
  have hσ : (c/3)*(1+|b|)*(1+(n : ℝ)^2) ≤ σ a := calc
    _ ≤ (c/3)*(1+|b|)*(3*(1+((n : ℝ)+θ)^2)) := mul_le_mul_of_nonneg_left hn (by positivity)
    _ = c*(1+|b|)*(1+((n : ℝ)+θ)^2) := by ring
    _ ≤ _ := hL
  have hcσ : c/3 ≤ σ a := ((le_mul_of_one_le_right hc'.le (le_add_of_nonneg_right (abs_nonneg b))).trans
    (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))).trans hσ
  have hσ₀ := hc'.trans_le hcσ
  have hK (w : ℂ) (hwr : r ≤ w.re) (hwR : w.re ≤ R) :
      ‖freeHyperbolicResolventKernel w (σ a)‖ ≤ H*V*W := by
    refine (hFree w _ hwr hwR hcσ).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) hσ (by linarith)) hC).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hc'.le (by positivity)]
    dsimp only [H,V,W]
    ring
  have hN' := free_radial_green_derivative_le_real_kernel z (by linarith) (σ a) hσ₀
  have hR := hK (z.re : ℂ) (by simpa only [Complex.ofReal_re]) (by simpa only [Complex.ofReal_re])
  have hD' : ‖((deriv σ a : ℝ) : ℂ)*deriv (freeHyperbolicResolventKernel z) (σ a)‖ ≤
      (D*M)*(H*V*W) := by
    rw [norm_mul,Complex.norm_real]
    calc
      _ ≤ (D*σ a)*((‖z‖/σ a)*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ a)‖) :=
        mul_le_mul hN hN' (norm_nonneg _) (by positivity)
      _ = (D*‖z‖)*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ a)‖ := by field_simp [hσ₀.ne']
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hzM hD) hR (norm_nonneg _) (by positivity)
  exact (add_le_add (hK z hz hz') hD').trans_eq (by ring)

set_option maxHeartbeats 1200000 in
-- Elaborate the two physical derivative formulas on the same product chart.
/-- Joint positive-waist continuity follows from the same full signed
row majorants, with the original normal derivative included. -/
theorem continuousOn_positive_local_pinching_rows (δ L A A₁ B r R M b : ℝ)
    (hδ : 0 < δ) (hδL : δ ≤ L) (hA : 0 < A) (hAA : A ≤ A₁) (hB : 0 ≤ B) (hBA : B < A)
    (hr : 1 / 2 < r) (hM : 0 ≤ M) (hbB : b ≤ B) :
    let V : Set (ℂ × ℝ × ℝ × ℝ) := {p | r ≤ p.1.re ∧ p.1.re ≤ R ∧ ‖p.1‖ ≤ M ∧
      δ ≤ p.2.1 ∧ p.2.1 ≤ L ∧ A ≤ p.2.2.1 ∧ p.2.2.1 ≤ A₁ ∧ |p.2.2.2| ≤ 1}
    ContinuousOn (fun p => pinchingSeparatedGreenRow p.1 p.2.1 p.2.2.1 b p.2.2.2) V ∧
      ContinuousOn (fun p => pinchingSeparatedNormalRow p.1 p.2.1 p.2.2.1 b p.2.2.2) V := by
  dsimp only
  by_cases hb0 : b = 0
  · simp only [hb0,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,lt_irrefl,false_and,ite_false]
    exact ⟨continuousOn_const,continuousOn_const⟩
  let X := ℂ × ℝ × ℝ × ℝ
  let V : Set X := {p | r ≤ p.1.re ∧ p.1.re ≤ R ∧ ‖p.1‖ ≤ M ∧
    δ ≤ p.2.1 ∧ p.2.1 ≤ L ∧ A ≤ p.2.2.1 ∧ p.2.2.1 ≤ A₁ ∧ |p.2.2.2| ≤ 1}
  let e (p : X) := p.2.1
  let a (p : X) := p.2.2.1
  let t (p : X) := p.2.2.2
  let σ (n : ℤ) (p : X) := localAreaDisplacement (e p) (a p) b ((n : ℝ)+t p)
  let N (n : ℤ) (p : X) := deriv (fun x => localAreaDisplacement (e p) x b ((n : ℝ)+t p)) (a p)
  let G (n : ℤ) (p : X) := freeHyperbolicResolventKernel p.1 (σ n p)
  let D (n : ℤ) (p : X) := (N n p : ℂ)*deriv (freeHyperbolicResolventKernel p.1) (σ n p)
  have he : Continuous e := continuous_fst.comp continuous_snd
  have ha : Continuous a := continuous_fst.comp (continuous_snd.comp continuous_snd)
  have ht : Continuous t := continuous_snd.comp (continuous_snd.comp continuous_snd)
  have hPos (p : X) (hp : p ∈ V) : 0 < e p ∧ 0 < a p := by
    obtain ⟨_,_,_,h₁,_,h₂,_,_⟩ := hp
    exact ⟨hδ.trans_le h₁,hA.trans_le h₂⟩
  have hS (n : ℤ) : ContinuousOn (σ n) V ∧ ContinuousOn (N n) V := by
    by_cases hb : 0 < b
    · let E (p : X) := (e p,a p,b,(n : ℝ)+t p)
      have hE : Continuous E := he.prodMk (ha.prodMk (continuous_const.prodMk (continuous_const.add ht)))
      have hE' : MapsTo E V {p | 0 < p.2.1 ∧ 0 < p.2.2.1} :=
        fun p hp => ⟨(hPos p hp).2,hb⟩
      refine ⟨?_,?_⟩
      · simpa only [σ,localAreaDisplacement,ite_eq_left hb,E] using
          ContinuousOn.comp' continuousOn_sameSideCylinderDisplacement hE.continuousOn hE'
      · refine (ContinuousOn.comp' continuousOn_same_side_area_radial_response hE.continuousOn hE').congr ?_
        intro p hp
        simp only [N,localAreaDisplacement,ite_eq_left hb,E]
        exact (same_side_area_radial_response_hasDerivAt _ _ b _ (hPos p hp).2 hb).deriv
    · let u := -b
      let P (p : X) := Real.sqrt ((e p)^2+(a p)^2)
      let Q (p : X) := Real.sqrt ((e p)^2+u^2)
      let S (p : X) := Real.cosh (e p*((n : ℝ)+t p))
      have hP : Continuous P := Real.continuous_sqrt.comp ((he.pow 2).add (ha.pow 2))
      have hQ : Continuous Q := Real.continuous_sqrt.comp ((he.pow 2).add continuous_const)
      have hS' : Continuous S := Real.continuous_cosh.comp (he.mul (continuous_const.add ht))
      have hE : ∀ p ∈ V, (e p)^2 ≠ 0 := fun p hp => pow_ne_zero _ (hPos p hp).1.ne'
      have hP' : ∀ p ∈ V, P p ≠ 0 := fun p hp => (Real.sqrt_pos.mpr
        (add_pos_of_pos_of_nonneg (sq_pos_of_pos (hPos p hp).1) (sq_nonneg _))).ne'
      have hDiv := (((hP.mul hQ).mul hS').add (ha.mul_const u)).continuousOn.div
        (he.pow 2).continuousOn hE
      have hNum := (((ha.continuousOn.div hP.continuousOn hP').mul hQ.continuousOn).mul
        hS'.continuousOn).add (continuousOn_const (c := u))
      have hNd := (hNum.const_mul 2).div (he.pow 2).continuousOn hE
      refine ⟨?_,?_⟩
      · simpa only [σ,localAreaDisplacement,ite_eq_right hb,acrossWaistAreaDisplacement,P,Q,S,u,
          Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.pow_apply]
          using ((hDiv.sub (continuousOn_const (c := (1 : ℝ)))).const_mul 2)
      · refine hNd.congr ?_
        intro p hp
        simp only [N,localAreaDisplacement,ite_eq_right hb]
        exact (across_waist_area_displacement_hasDerivAt (e p) (a p) u _ (hPos p hp).1).deriv
  obtain ⟨c,hc,_,_,hDisp⟩ := positive_local_pinching_displacement δ L A A₁ B hδ hδL hA hAA hB hBA
  have hσ₀ (n : ℤ) (p : X) (hp : p ∈ V) : 0 < σ n p := by
    obtain ⟨_,_,_,h₁,h₂,h₃,h₄,_⟩ := hp
    exact (by positivity : 0 < c*(1+|b|)*(1+((n : ℝ)+t p)^2)).trans_le
      (hDisp (e p) (a p) b _ h₁ h₂ h₃ h₄ hbB).1
  have hTerm (n : ℤ) : ContinuousOn (G n) V ∧ ContinuousOn (D n) V := by
    let E (p : X) := (p.1,σ n p)
    have hE : ContinuousOn E V := continuous_fst.continuousOn.prodMk (hS n).1
    have hE' : MapsTo E V {p | 0 < p.1.re ∧ 0 < p.2} :=
      fun p hp => ⟨(by linarith : 0 < r).trans_le hp.1,hσ₀ n p hp⟩
    have hG : ContinuousOn (G n) V := by
      change ContinuousOn ((fun q : ℂ × ℝ => freeHyperbolicResolventKernel q.1 q.2) ∘ E) V
      exact free_hyperbolic_resolvent_kernel_continuousOn.comp hE hE'
    have hD : ContinuousOn (fun p : X => deriv (freeHyperbolicResolventKernel p.1) (σ n p)) V := by
      change ContinuousOn ((fun q : ℂ × ℝ => deriv (freeHyperbolicResolventKernel q.1) q.2) ∘ E) V
      exact free_hyperbolic_resolvent_radial_derivative_continuousOn.comp hE hE'
    have hN : ContinuousOn (fun p : X => (N n p : ℂ)) V :=
      Complex.continuous_ofReal.comp_continuousOn (hS n).2
    exact ⟨hG,hN.mul hD⟩
  obtain ⟨C,hC,hBound⟩ := positive_local_pinching_green_row_term_bounds δ L A A₁ B r R M
    hδ hδL hA hAA hB hBA hr hM
  let W (n : ℤ) := C*(1+|b|)^(-r)*(1+(n : ℝ)^2)^(-r)
  obtain ⟨_,_,hLat⟩ := shifted_quadratic_lattice_majorant r hr
  have hW : Summable W := by
    have h := (hLat 1 0 le_rfl ⟨le_rfl,zero_le_one⟩).1.mul_left (C*(1+|b|)^(-r))
    simpa only [W,one_pow,add_zero] using h
  have hEst (n : ℤ) (p : X) (hp : p ∈ V) : ‖G n p‖ + ‖D n p‖ ≤ W n := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hp
    exact hBound p.1 (e p) (a p) b (t p) h₁ h₂ h₃ h₄ h₅ h₆ h₇ hbB h₈ n
  have hG := continuousOn_tsum (fun n => (hTerm n).1) hW (fun n p hp =>
    (le_add_of_nonneg_right (norm_nonneg (D n p))).trans (hEst n p hp))
  have hD := continuousOn_tsum (fun n => (hTerm n).2) hW (fun n p hp =>
    (le_add_of_nonneg_left (norm_nonneg (G n p))).trans (hEst n p hp))
  refine ⟨hG.congr ?_,hD.congr ?_⟩ <;> intro p hp
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · simp only [G,σ,localAreaDisplacement,pinchingSeparatedGreenRow,ite_eq_right hb.not_gt,
        ite_eq_left (show b < 0 ∧ 0 < e p from ⟨hb,(hPos p hp).1⟩),e,a,t]
    · simp only [G,σ,localAreaDisplacement,pinchingSeparatedGreenRow,ite_eq_left hb,e,a,t]
  · rcases lt_or_gt_of_ne hb0 with hb | hb
    · simp only [D,N,σ,localAreaDisplacement,pinchingSeparatedNormalRow,acrossWaistNormalGreenTerm,
        ite_eq_right hb.not_gt,ite_eq_left (show b < 0 ∧ 0 < e p from ⟨hb,(hPos p hp).1⟩),e,a,t]
    · simp only [D,N,σ,localAreaDisplacement,pinchingSeparatedNormalRow,sameSideCylinderNormalTerm,
        ite_eq_left hb,e,a,t]

/-- At each positive waist the exact separated normal row differentiates
the full cyclic Green series in the physical radial coordinate. -/
theorem hasDerivAt_positive_local_pinching_row (z : ℂ) (ell a b θ : ℝ)
    (hz : 1 / 2 < z.re) (he : 0 < ell) (ha : 0 < a) (hab : b < a) (ht : |θ| ≤ 1) :
    HasDerivAt (fun x => pinchingSeparatedGreenRow z ell x b θ)
      (pinchingSeparatedNormalRow z ell a b θ) a := by
  by_cases hb0 : b = 0
  · simpa only [hb0,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,lt_irrefl,false_and,
      ite_false] using hasDerivAt_const a (0 : ℂ)
  let B := max b 0
  let A := (B+a)/2
  let A₁ := a+1
  let U := Ioo A A₁
  have hB : 0 ≤ B := le_max_right _ _
  have hBa : B < a := max_lt hab ha
  have hBA : B < A := by dsimp only [A]; linarith
  have hA : 0 < A := hB.trans_lt hBA
  have haU : a ∈ U := by change A < a ∧ a < A₁; dsimp only [A,A₁]; constructor <;> linarith
  have hAA := haU.1.le.trans haU.2.le
  obtain ⟨C,_,hN⟩ := positive_local_pinching_green_row_term_bounds ell ell A A₁ B
    z.re z.re ‖z‖ he le_rfl hA hAA hB hBA hz (norm_nonneg _)
  obtain ⟨c,hc,_,_,hσ⟩ := positive_local_pinching_displacement ell ell A A₁ B
    he le_rfl hA hAA hB hBA
  let σ (n : ℤ) (x : ℝ) := localAreaDisplacement ell x b ((n : ℝ)+θ)
  let G (n : ℤ) (x : ℝ) := freeHyperbolicResolventKernel z (σ n x)
  let D (n : ℤ) (x : ℝ) := ((deriv (σ n) x : ℝ) : ℂ)*deriv (freeHyperbolicResolventKernel z) (σ n x)
  let W (n : ℤ) := C*(1+|b|)^(-z.re)*(1+(n : ℝ)^2)^(-z.re)
  obtain ⟨_,_,hLat⟩ := shifted_quadratic_lattice_majorant z.re hz
  have hW : Summable W := by
    simpa only [W,one_pow,add_zero] using
      ((hLat 1 0 le_rfl ⟨le_rfl,zero_le_one⟩).1.mul_left (C*(1+|b|)^(-z.re)))
  have hTerm (n : ℤ) (x : ℝ) (hx : x ∈ U) : ‖G n x‖ + ‖D n x‖ ≤ W n :=
    hN z ell x b θ le_rfl le_rfl le_rfl le_rfl le_rfl hx.1.le hx.2.le (le_max_left _ _) ht n
  have hDeriv (n : ℤ) (x : ℝ) (hx : x ∈ U) : HasDerivAt (G n) (D n x) x := by
    have hσ₀ : 0 < σ n x := by
      exact (by positivity : 0 < c*(1+|b|)*(1+((n : ℝ)+θ)^2)).trans_le
        (hσ ell x b _ le_rfl le_rfl hx.1.le hx.2.le (le_max_left _ _)).1
    have hDif : DifferentiableAt ℝ (σ n) x := by
      by_cases hb : 0 < b
      · simpa only [σ,localAreaDisplacement,ite_eq_left hb] using
          (same_side_area_radial_response_hasDerivAt ell x b ((n : ℝ)+θ) (hA.trans hx.1) hb).differentiableAt
      · simpa only [σ,localAreaDisplacement,ite_eq_right hb] using
          (across_waist_area_displacement_hasDerivAt ell x (-b) ((n : ℝ)+θ) he).differentiableAt
    have hG := (free_hyperbolic_resolvent_radial_derivatives z (by linarith) (σ n x) hσ₀).1
      |>.differentiableAt.hasDerivAt
    simpa only [G,D,Function.comp_def,Complex.real_smul] using hG.scomp x hDif.hasDerivAt
  have hBase : Summable (fun n => G n a) :=
    .of_norm_bounded hW (fun n => (le_add_of_nonneg_right (norm_nonneg _)).trans (hTerm n a haU))
  have h := hasDerivAt_tsum_of_isPreconnected hW isOpen_Ioo (convex_Ioo A A₁).isPreconnected
    hDeriv (fun n x hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (hTerm n x hx)) haU hBase haU
  rcases lt_or_gt_of_ne hb0 with hb | hb
  · simpa only [G,D,σ,localAreaDisplacement,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
      acrossWaistNormalGreenTerm,ite_eq_right hb.not_gt,ite_eq_left (show b < 0 ∧ 0 < ell from ⟨hb,he⟩)] using h
  · simpa only [G,D,σ,localAreaDisplacement,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
      sameSideCylinderNormalTerm,ite_eq_left hb] using h

set_option maxHeartbeats 1200000 in
-- Elaborate the two original cyclic series with their common local holomorphic bounds.
/-- The fixed physical coordinate matrix uses the original holomorphic
scalar and radial Green rows on the complete spectral half-plane. -/
theorem analyticOnNhd_actual_separated_pinching_rows (ell a b θ : ℝ)
    (hEll : 0 ≤ ell) (ha : 0 < a) (hab : b < a) (ht : |θ| ≤ 1) :
    AnalyticOnNhd ℂ (fun z => pinchingSeparatedGreenRow z ell a b θ) {z | 1/2 < z.re} ∧
      AnalyticOnNhd ℂ (fun z => pinchingSeparatedNormalRow z ell a b θ) {z | 1/2 < z.re} := by
  have hFound : b ≠ 0 → (0 < b ∨ 0 < ell) →
      ∃ c > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ξ,
        c*(1+ξ^2) ≤ localAreaDisplacement ell a b ξ ∧
        ‖deriv (fun x => localAreaDisplacement ell x b ξ) a‖ ≤ C*localAreaDisplacement ell a b ξ := by
    intro hb0 hbOr
    rcases hEll.eq_or_lt with he | he
    · have hb : 0 < b := hbOr.resolve_right (by rw [← he]; exact lt_irrefl _)
      let q := (a-b)^2/(a*b)
      let c := min q (a*b)
      let d := a-b
      have hd : 0 < d := sub_pos.mpr hab
      have hq : 0 < q := div_pos (sq_pos_of_pos hd) (mul_pos ha hb)
      refine ⟨c,lt_min hq (mul_pos ha hb),2/d+1/a,(by dsimp only [d]; positivity),?_⟩
      intro ξ
      simp only [localAreaDisplacement,ite_eq_left hb,← he]
      constructor
      · rw [sameSideCylinderDisplacement_zero_formula _ _ _ ha hb,mul_add,mul_one]
        exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
      · exact same_side_radial_derivative_gap_bound a d a b 0 ξ ha hd le_rfl hb (le_abs_self _)
    · let B := max b 0
      obtain ⟨c,hc,C,hC,hBound⟩ := positive_local_pinching_displacement ell ell a a B he le_rfl
        ha le_rfl (le_max_right _ _) (max_lt hab ha)
      refine ⟨c,hc,C,hC,fun ξ => ?_⟩
      obtain ⟨h,d⟩ := hBound ell a b ξ le_rfl le_rfl le_rfl le_rfl (le_max_left _ _)
      exact ⟨(mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)).trans h,d⟩
  by_cases hb0 : b = 0
  · simp only [hb0,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,lt_irrefl,false_and,ite_false]
    exact ⟨analyticOnNhd_const,analyticOnNhd_const⟩
  by_cases hActive : 0 < b ∨ 0 < ell
  swap
  · have hb := not_lt.mp (fun h => hActive (Or.inl h))
    have he := fun h => hActive (Or.inr h)
    simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_right (not_lt.mpr hb),
      ite_eq_right (fun q : b < 0 ∧ 0 < ell => he q.2)]
    exact ⟨analyticOnNhd_const,analyticOnNhd_const⟩
  obtain ⟨c,hc,C,hC,hBounds⟩ := hFound hb0 hActive
  let σ (n : ℤ) (x : ℝ) := localAreaDisplacement ell x b ((n : ℝ)+θ)
  let F (n : ℤ) (z : ℂ) := freeHyperbolicResolventKernel z (σ n a)
  let D (n : ℤ) (z : ℂ) := ((deriv (σ n) a : ℝ) : ℂ)*deriv (freeHyperbolicResolventKernel z) (σ n a)
  have hθ₂ : θ^2 ≤ 1 := by
    simpa only [sq_abs,one_pow] using (sq_le_sq₀ (abs_nonneg θ) zero_le_one).mpr ht
  have hShift (n : ℤ) : (c/3)*(1+(n : ℝ)^2) ≤ σ n a := by
    have hN : 1+(n : ℝ)^2 ≤ 3*(1+((n : ℝ)+θ)^2) := by
      nlinarith only [hθ₂,sq_nonneg ((n : ℝ)+2*θ),sq_nonneg ((n : ℝ)+θ)]
    calc
      _ ≤ (c/3)*(3*(1+((n : ℝ)+θ)^2)) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = c*(1+((n : ℝ)+θ)^2) := by ring
      _ ≤ _ := (hBounds _).1
  have hc' : 0 < c/3 := by positivity
  have hFloor (n : ℤ) : c/3 ≤ σ n a :=
    (le_mul_of_one_le_right hc'.le (le_add_of_nonneg_right (sq_nonneg _))).trans (hShift n)
  have hLocal (z₀ : ℂ) (hz₀ : 1/2 < z₀.re) :
      AnalyticAt ℂ (fun z => ∑' n, F n z) z₀ ∧ AnalyticAt ℂ (fun z => ∑' n, D n z) z₀ := by
    let r := ((1/2 : ℝ)+z₀.re)/2
    let R := z₀.re+1
    let M := ‖z₀‖+1
    let U : Set ℂ := {z | r < z.re ∧ z.re < R ∧ ‖z‖ < M}
    have hr : 1/2 < r := by dsimp only [r]; linarith
    have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt Complex.continuous_re continuous_const).inter (isOpen_lt continuous_norm continuous_const))
    have hzU : z₀ ∈ U := ⟨by dsimp only [r]; linarith,lt_add_one _,lt_add_one _⟩
    obtain ⟨A,hA,hFree⟩ := free_hyperbolic_resolvent_kernel_power_bound r R (c/3) (by linarith) hc'
    obtain ⟨_,_,hLat⟩ := shifted_quadratic_lattice_majorant r hr
    let H := A*(c/3)^(-r)
    let W (n : ℤ) := (1+(n : ℝ)^2)^(-r)
    have hW : Summable W := by
      simpa only [W,one_pow,add_zero] using (hLat 1 0 le_rfl ⟨le_rfl,zero_le_one⟩).1
    have hNorm (n : ℤ) (z : ℂ) (hz : r ≤ z.re) (hR : z.re ≤ R) : ‖F n z‖ ≤ H*W n := by
      refine (hFree z _ hz hR (hFloor n)).trans ?_
      refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
        (by positivity) (hShift n) (by linarith)) hA).trans_eq ?_
      rw [Real.mul_rpow hc'.le (by positivity)]
      dsimp only [H,W,F]
      ring
    have hDNorm (n : ℤ) (z : ℂ) (hz : z ∈ U) : ‖D n z‖ ≤ (C*M*H)*W n := by
      have hσ := hc'.trans_le (hFloor n)
      have hDer := free_radial_green_derivative_le_real_kernel z (by linarith [hz.1]) (σ n a) hσ
      have hK := hNorm n (z.re : ℂ) (by simpa only [Complex.ofReal_re] using hz.1.le)
        (by simpa only [Complex.ofReal_re] using hz.2.1.le)
      dsimp only [D]
      rw [norm_mul,Complex.norm_real]
      calc
        _ ≤ (C*σ n a)*((‖z‖/σ n a)*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n a)‖) :=
          mul_le_mul (hBounds _).2 hDer (norm_nonneg _) (by positivity)
        _ = C*‖z‖*‖freeHyperbolicResolventKernel (z.re : ℂ) (σ n a)‖ := by field_simp [hσ.ne']
        _ ≤ C*M*(H*W n) := mul_le_mul (mul_le_mul_of_nonneg_left hz.2.2.le hC)
          hK (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hFR (n : ℤ) : DifferentiableOn ℂ (F n) U :=
      (free_hyperbolic_resolvent_kernel_analyticOnNhd _ (hc'.trans_le (hFloor n))).differentiableOn.mono
        (fun _ hz => (by linarith : 0 < r).trans hz.1)
    have hDR (n : ℤ) : DifferentiableOn ℂ (D n) U :=
      ((free_hyperbolic_resolvent_radial_derivative_analyticOnNhd _
        (hc'.trans_le (hFloor n))).differentiableOn.mono
        (fun _ hz => (by linarith : 0 < r).trans hz.1)).const_mul _
    exact ⟨(Complex.differentiableOn_tsum_of_summable_norm (hW.mul_left H) hFR hU
      (fun n z hz => hNorm n z hz.1.le hz.2.1.le)).analyticOnNhd hU z₀ hzU,
      (Complex.differentiableOn_tsum_of_summable_norm (hW.mul_left (C*M*H)) hDR hU
        hDNorm).analyticOnNhd hU z₀ hzU⟩
  have hF : (fun z => pinchingSeparatedGreenRow z ell a b θ) = fun z => ∑' n, F n z := by
    funext z
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · have he := hActive.resolve_left hb.not_gt
      simp only [pinchingSeparatedGreenRow,ite_eq_right hb.not_gt,ite_eq_left (show b < 0 ∧ 0 < ell from
        ⟨hb,he⟩),F,σ,localAreaDisplacement]
    · simp only [pinchingSeparatedGreenRow,ite_eq_left hb,F,σ,localAreaDisplacement]
  have hD : (fun z => pinchingSeparatedNormalRow z ell a b θ) = fun z => ∑' n, D n z := by
    funext z
    rcases lt_or_gt_of_ne hb0 with hb | hb
    · have he := hActive.resolve_left hb.not_gt
      simp only [pinchingSeparatedNormalRow,ite_eq_right hb.not_gt,ite_eq_left (show b < 0 ∧ 0 < ell from
        ⟨hb,he⟩),D,σ,localAreaDisplacement,acrossWaistNormalGreenTerm]
    · simp only [pinchingSeparatedNormalRow,ite_eq_left hb,D,σ,localAreaDisplacement,sameSideCylinderNormalTerm]
  rw [hF,hD]
  exact ⟨fun z hz => (hLocal z hz).1,fun z hz => (hLocal z hz).2⟩

end WP.V5.Spectral.SchulzeExact
