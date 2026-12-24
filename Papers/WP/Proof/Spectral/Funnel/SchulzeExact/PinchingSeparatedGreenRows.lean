import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderInwardGreenEnvelope
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderAcrossWaistGreenEnvelope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The true periodized compact-to-end rows in the fixed physical area
model, including the pinching limit on the whole signed cylinder. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The separated scalar Green row. The separating axis has zero area;
we choose the zero representative there and on the missing cusp side. -/
def pinchingSeparatedGreenRow (z : ℂ) (ell a b θ : ℝ) : ℂ :=
  if 0 < b then
    ∑' n : ℤ, freeHyperbolicResolventKernel z
      (sameSideCylinderDisplacement ell a b ((n : ℝ)+θ))
  else if b < 0 ∧ 0 < ell then
    ∑' n : ℤ, freeHyperbolicResolventKernel z
      (acrossWaistAreaDisplacement ell a (-b) ((n : ℝ)+θ))
  else 0

/-- The corresponding first normal row, differentiated at the physical
transition cutoff on the retained side. -/
def pinchingSeparatedNormalRow (z : ℂ) (ell a b θ : ℝ) : ℂ :=
  if 0 < b then
    ∑' n : ℤ, sameSideCylinderNormalTerm z ell a b ((n : ℝ)+θ)
  else if b < 0 ∧ 0 < ell then
    ∑' n : ℤ, acrossWaistNormalGreenTerm z ell a (-b) ((n : ℝ)+θ)
  else 0

private theorem pinching_integer_period (F : ℝ → ℂ) (θ : ℝ) (m : ℤ) :
    (∑' n : ℤ, F ((n : ℝ)+(θ+(m : ℝ)))) = ∑' n : ℤ, F ((n : ℝ)+θ) := by
  rw [← (Equiv.addRight m).tsum_eq (fun n : ℤ => F ((n : ℝ)+θ))]
  apply tsum_congr
  intro n
  change F ((n : ℝ)+(θ+(m : ℝ))) = F (((n+m : ℤ) : ℝ)+θ)
  congr 1
  push_cast
  ring

/-- Changing the horizontal branch in the physical chart leaves both
original rows unchanged, also on the pinching limit. -/
theorem pinching_separated_rows_add_integer (z : ℂ) (ell a b θ : ℝ) (m : ℤ) :
    pinchingSeparatedGreenRow z ell a b (θ+(m : ℝ)) = pinchingSeparatedGreenRow z ell a b θ ∧
      pinchingSeparatedNormalRow z ell a b (θ+(m : ℝ)) = pinchingSeparatedNormalRow z ell a b θ := by
  by_cases hb : 0 < b
  · simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_left hb]
    exact ⟨pinching_integer_period (fun ξ => freeHyperbolicResolventKernel z
      (sameSideCylinderDisplacement ell a b ξ)) θ m,
      pinching_integer_period (sameSideCylinderNormalTerm z ell a b) θ m⟩
  · by_cases h : b < 0 ∧ 0 < ell
    · simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_right hb,ite_eq_left h]
      exact ⟨pinching_integer_period (fun ξ => freeHyperbolicResolventKernel z
        (acrossWaistAreaDisplacement ell a (-b) ξ)) θ m,
        pinching_integer_period (acrossWaistNormalGreenTerm z ell a (-b)) θ m⟩
    · simp [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,hb,h]

/-- On each actual point of the discarded side, the separated model
rows tend to zero at the joint pinching and spectral limit. -/
theorem tendsto_pinching_opposite_rows_zero {T : Type*} (l : Filter T)
    (z : T → ℂ) (ell a θ : T → ℝ) (b r R A M : ℝ)
    (hb : b < 0) (hr : 1 / 2 < r) (hA : 0 < A) (hM : 0 ≤ M)
    (hEll : Tendsto ell l (𝓝 0))
    (hDom : ∀ᶠ p in l, r ≤ (z p).re ∧ (z p).re ≤ R ∧ ‖z p‖ ≤ M ∧
      0 ≤ ell p ∧ ell p ≤ 1 ∧ 2 * ell p ≤ A ∧ A ≤ a p ∧ θ p ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun p => pinchingSeparatedGreenRow (z p) (ell p) (a p) b (θ p)) l (𝓝 0) ∧
    Tendsto (fun p => pinchingSeparatedNormalRow (z p) (ell p) (a p) b (θ p)) l (𝓝 0) := by
  obtain ⟨C,hC,hBound⟩ := across_waist_green_and_normal_rows_envelope r R A M hr hA hM
  let W (p : T) := C * (ell p)^(2*r-1) * (-b)^(-r)
  have hR : 0 < 2*r-1 := by linarith
  have hP := (Real.continuousAt_rpow_const 0 (2*r-1) (Or.inr hR.le)).tendsto.comp hEll
  have hP' : Tendsto (fun p => (ell p)^(2*r-1)) l (𝓝 0) := by
    simpa only [Function.comp_def, Real.zero_rpow hR.ne'] using hP
  have hW : Tendsto W l (𝓝 0) := by
    simpa only [W,mul_zero,zero_mul] using (hP'.const_mul C).mul_const ((-b)^(-r))
  have hRows : ∀ᶠ p in l,
      ‖pinchingSeparatedGreenRow (z p) (ell p) (a p) b (θ p)‖ ≤ W p ∧
      ‖pinchingSeparatedNormalRow (z p) (ell p) (a p) b (θ p)‖ ≤ W p := by
    filter_upwards [hDom] with p hp
    obtain ⟨hz,hz',hzM,hEll₀,hEll₁,hEllA,ha,hθ⟩ := hp
    have hB : 0 < -b := neg_pos.mpr hb
    by_cases h : 0 < ell p
    · obtain ⟨hK,hD,hSum⟩ := hBound (z p) (ell p) (a p) (-b) (θ p) hz hz' hzM
        h hEll₁ hEllA ha hB.le hθ
      let q := Real.sqrt ((ell p)^2+(-b)^2)
      have hq : -b ≤ q := (Real.le_sqrt hB.le (by positivity)).mpr
        (le_add_of_nonneg_left (sq_nonneg _))
      have hW' : C*(ell p)^(2*r-1)*q^(-r) ≤ W p :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hB hq (by linarith)) (by positivity)
      have h₁ := norm_tsum_le_tsum_norm hK
      have h₂ := norm_tsum_le_tsum_norm hD
      simp only [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_right hb.not_gt,
        ite_eq_left (show b < 0 ∧ 0 < ell p from ⟨hb,h⟩)]
      exact ⟨h₁.trans ((le_add_of_nonneg_right (tsum_nonneg fun _ => norm_nonneg _)).trans
        (hSum.trans hW')), h₂.trans ((le_add_of_nonneg_left (tsum_nonneg fun _ => norm_nonneg _)).trans
        (hSum.trans hW'))⟩
    · have hZ : ell p = 0 := le_antisymm (not_lt.mp h) hEll₀
      simp [pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,hb.not_gt,h,W,hZ,Real.zero_rpow hR.ne']
  exact ⟨squeeze_zero_norm' (hRows.mono fun _ h => h.1) hW,
    squeeze_zero_norm' (hRows.mono fun _ h => h.2) hW⟩

set_option maxHeartbeats 1200000 in
/-- At every genuine retained-side point, both periodized rows are
jointly continuous in the waist, spectral parameter and moving compact
transition coordinates. The theorem includes the literal cusp `ell=0`. -/
theorem continuousOn_pinching_retained_rows (r R A M b : ℝ)
    (hr : 1 / 2 < r) (hA : 0 < A) (hM : 0 ≤ M) (hb : 0 < b) (hbA : b ≤ A/2) :
    let V : Set (ℂ × ℝ × ℝ × ℝ) := {p | r ≤ p.1.re ∧ p.1.re ≤ R ∧ ‖p.1‖ ≤ M ∧
      0 ≤ p.2.1 ∧ p.2.1 ≤ A ∧ A ≤ p.2.2.1 ∧
      Real.sqrt (p.2.1^2+b^2) ≤ 1 ∧ p.2.2.2 ∈ Icc (0 : ℝ) 1}
    ContinuousOn (fun p => pinchingSeparatedGreenRow p.1 p.2.1 p.2.2.1 b p.2.2.2) V ∧
      ContinuousOn (fun p => pinchingSeparatedNormalRow p.1 p.2.1 p.2.2.1 b p.2.2.2) V ∧
      ∀ p ∈ V, A < p.2.2.1 → HasDerivAt
        (fun x => pinchingSeparatedGreenRow p.1 p.2.1 x b p.2.2.2)
        (pinchingSeparatedNormalRow p.1 p.2.1 p.2.2.1 b p.2.2.2) p.2.2.1 := by
  dsimp only
  let X := ℂ × ℝ × ℝ × ℝ
  let V : Set X := {p | r ≤ p.1.re ∧ p.1.re ≤ R ∧ ‖p.1‖ ≤ M ∧
    0 ≤ p.2.1 ∧ p.2.1 ≤ A ∧ A ≤ p.2.2.1 ∧
    Real.sqrt (p.2.1^2+b^2) ≤ 1 ∧ p.2.2.2 ∈ Icc (0 : ℝ) 1}
  let σ (n : ℤ) (p : X) := sameSideCylinderDisplacement p.2.1 p.2.2.1 b ((n : ℝ)+p.2.2.2)
  let c := (A/8)*b/3
  have hc : 0 < c := by dsimp only [c]; positivity
  have hGauge (n : ℤ) (p : X) (hp : p ∈ V) : c * (1+(n : ℝ)^2) ≤ σ n p := by
    obtain ⟨_,_,_,he,heA,ha,hq₁,hθ⟩ := hp
    let q := Real.sqrt (p.2.1^2+b^2)
    let x := (n : ℝ) + p.2.2.2
    have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
    have hqb : b ≤ q := (Real.le_sqrt hb.le (by positivity)).mpr
      (le_add_of_nonneg_left (sq_nonneg _))
    have hqi : 1 ≤ q⁻¹ := (one_le_inv₀ hq).mpr hq₁
    have hqi₂ : 1 ≤ q⁻¹^2 := by nlinarith
    have hθ₂ : p.2.2.2^2 ≤ 1 := by simpa only [one_pow] using (sq_le_sq₀ hθ.1 zero_le_one).mpr hθ.2
    have hN : 1+(n : ℝ)^2 ≤ 3*(1+x^2) := by
      dsimp only [x]
      nlinarith only [hθ₂,sq_nonneg ((n : ℝ)+2*p.2.2.2),sq_nonneg ((n : ℝ)+p.2.2.2)]
    calc
      c*(1+(n : ℝ)^2) ≤ c*(3*(1+x^2)) := mul_le_mul_of_nonneg_left hN hc.le
      _ = (A/8)*b*(1+x^2) := by dsimp only [c]; ring
      _ ≤ (A/8)*q*(q⁻¹^2+x^2) := mul_le_mul
        (mul_le_mul_of_nonneg_left hqb (by positivity)) (add_le_add hqi₂ le_rfl)
        (by positivity) (by positivity)
      _ ≤ _ := sameSideCylinderDisplacement_inward_lower A _ _ b x hA he heA ha hb hbA
  have hFloor (n : ℤ) (p : X) (hp : p ∈ V) : c ≤ σ n p :=
    (le_mul_of_one_le_right hc.le (le_add_of_nonneg_right (sq_nonneg _))).trans (hGauge n p hp)
  obtain ⟨C,hC,hKernel⟩ := free_hyperbolic_resolvent_kernel_power_bound r R c (by linarith) hc
  let B (n : ℤ) := (1+(n : ℝ)^2)^(-r)
  obtain ⟨_,_,hLat⟩ := shifted_quadratic_lattice_majorant r hr
  have hB : Summable B := by
    simpa only [B,one_pow,add_zero] using (hLat 1 0 le_rfl ⟨le_rfl,zero_le_one⟩).1
  let H := C*c^(-r)
  have hScalar (p : X) (hp : p ∈ V) (n : ℤ) (w : ℂ) (hwr : r ≤ w.re) (hwR : w.re ≤ R) :
      ‖freeHyperbolicResolventKernel w (σ n p)‖ ≤ H*B n := by
    refine (hKernel w _ hwr hwR (hFloor n p hp)).trans ?_
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (by positivity) (hGauge n p hp) (by linarith)) hC).trans_eq ?_
    rw [Real.mul_rpow hc.le (by positivity)]
    dsimp only [H,B]
    ring
  let K (n : ℤ) (p : X) := freeHyperbolicResolventKernel p.1 (σ n p)
  let D (n : ℤ) (p : X) := sameSideCylinderNormalTerm p.1 p.2.1 p.2.2.1 b ((n : ℝ)+p.2.2.2)
  have hTerm (n : ℤ) : ContinuousOn (K n) V ∧ ContinuousOn (D n) V := by
    let E (p : X) := (p.2.1,p.2.2.1,b,(n : ℝ)+p.2.2.2)
    have hE : Continuous E := by unfold E; fun_prop
    have hE' : MapsTo E V {p | 0 < p.2.1 ∧ 0 < p.2.2.1} :=
      fun _ hp => ⟨hA.trans_le hp.2.2.2.2.2.1,hb⟩
    have hS : ContinuousOn (σ n) V := by
      change ContinuousOn ((fun p : ℝ × ℝ × ℝ × ℝ =>
        sameSideCylinderDisplacement p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ E) V
      exact continuousOn_sameSideCylinderDisplacement.comp hE.continuousOn hE'
    let F (p : X) := (p.1,σ n p)
    have hF : ContinuousOn F V := continuous_fst.continuousOn.prodMk hS
    have hF' : MapsTo F V {p | 0 < p.1.re ∧ 0 < p.2} :=
      fun p hp => ⟨(by linarith : 0 < r).trans_le hp.1,hc.trans_le (hFloor n p hp)⟩
    have hFree : ContinuousOn (K n) V := by
      change ContinuousOn ((fun q : ℂ × ℝ => freeHyperbolicResolventKernel q.1 q.2) ∘ F) V
      exact free_hyperbolic_resolvent_kernel_continuousOn.comp hF hF'
    refine ⟨hFree,?_⟩
    let N (p : X) := sameSideAreaRadialResponse p.2.1 p.2.2.1 b ((n : ℝ)+p.2.2.2)
    have hN : ContinuousOn N V := by
      change ContinuousOn ((fun p : ℝ × ℝ × ℝ × ℝ =>
        sameSideAreaRadialResponse p.1 p.2.1 p.2.2.1 p.2.2.2) ∘ E) V
      exact continuousOn_same_side_area_radial_response.comp hE.continuousOn hE'
    have hD : ContinuousOn (fun p : X => deriv (freeHyperbolicResolventKernel p.1) (σ n p)) V := by
      change ContinuousOn ((fun q : ℂ × ℝ => deriv (freeHyperbolicResolventKernel q.1) q.2) ∘ F) V
      exact free_hyperbolic_resolvent_radial_derivative_continuousOn.comp hF hF'
    have hNC : ContinuousOn (fun p : X => (N p : ℂ)) V := Complex.continuous_ofReal.comp_continuousOn hN
    apply (hNC.mul hD).congr
    intro p hp
    change D n p = ((N p : ℝ) : ℂ) * deriv (freeHyperbolicResolventKernel p.1) (σ n p)
    unfold D sameSideCylinderNormalTerm
    rw [(same_side_area_radial_response_hasDerivAt _ _ b _ (hE' hp).1 hb).deriv]
  have hNormal (n : ℤ) (p : X) (hp : p ∈ V) : ‖D n p‖ ≤ ((5/A)*M*H)*B n := by
    have hp' := hp
    obtain ⟨hz,hz',hzM,_,_,ha,_,_⟩ := hp'
    have hσ : 0 < σ n p := hc.trans_le (hFloor n p hp)
    have hDA := same_side_inward_displacement_radial_derivative_bound A p.2.2.1 b p.2.1
      ((n : ℝ)+p.2.2.2) hA ha hb hbA
    have hDG := free_radial_green_derivative_le_real_kernel p.1 (by linarith) (σ n p) hσ
    have hK := hScalar p hp n (p.1.re : ℂ) (by simpa only [Complex.ofReal_re])
      (by simpa only [Complex.ofReal_re])
    dsimp only [D,sameSideCylinderNormalTerm]
    rw [norm_mul,Complex.norm_real]
    calc
      _ ≤ ((5/A)*σ n p)*((‖p.1‖/σ n p)*‖freeHyperbolicResolventKernel (p.1.re : ℂ) (σ n p)‖) :=
        mul_le_mul hDA hDG (norm_nonneg _) (by positivity)
      _ = (5/A)*‖p.1‖*‖freeHyperbolicResolventKernel (p.1.re : ℂ) (σ n p)‖ :=
        by field_simp [hA.ne',hσ.ne']
      _ ≤ (5/A)*M*(H*B n) := mul_le_mul (mul_le_mul_of_nonneg_left hzM (by positivity))
        hK (norm_nonneg _) (by positivity)
      _ = _ := by ring
  refine ⟨?_,?_,?_⟩
  · have h := continuousOn_tsum (fun n => (hTerm n).1) (hB.mul_left H)
      (fun n p hp => hScalar p hp n p.1 hp.1 hp.2.1)
    simpa only [K,σ,pinchingSeparatedGreenRow,ite_eq_left hb] using h
  · have h := continuousOn_tsum (fun n => (hTerm n).2) (hB.mul_left ((5/A)*M*H)) hNormal
    simpa only [D,pinchingSeparatedNormalRow,ite_eq_left hb] using h
  · intro p hp hpa
    let Y (x : ℝ) : X := (p.1,p.2.1,x,p.2.2.2)
    have hY (x : ℝ) (hx : x ∈ Ioi A) : Y x ∈ V := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,_,h₇,h₈⟩ := hp
      exact ⟨h₁,h₂,h₃,h₄,h₅,hx.le,h₇,h₈⟩
    have hDeriv (n : ℤ) (x : ℝ) (hx : x ∈ Ioi A) :
        HasDerivAt (fun a => K n (Y a)) (D n (Y x)) x := by
      let σ₀ := σ n (Y x)
      have hσ : 0 < σ₀ := hc.trans_le (hFloor n (Y x) (hY x hx))
      have hσ' := (same_side_displacement_radial_differentiableAt p.2.1 x b
        ((n : ℝ)+p.2.2.2) (hA.trans hx) hb).hasDerivAt
      have hz : 0 < p.1.re := (by linarith : 0 < r).trans_le hp.1
      have hK' := (free_hyperbolic_resolvent_radial_derivatives p.1 hz σ₀ hσ).1
        |>.differentiableAt.hasDerivAt
      simpa only [K,D,Y,σ₀,Function.comp_def,sameSideCylinderNormalTerm,Complex.real_smul] using
        hK'.scomp x hσ'
    have hBase : Summable (fun n => K n p) :=
      .of_norm_bounded (hB.mul_left H) (fun n => hScalar p hp n p.1 hp.1 hp.2.1)
    have h := hasDerivAt_tsum_of_isPreconnected (hB.mul_left ((5/A)*M*H)) isOpen_Ioi
      (convex_Ioi A).isPreconnected hDeriv
      (fun n x hx => hNormal n (Y x) (hY x hx)) hpa hBase hpa
    simpa only [K,D,Y,σ,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,ite_eq_left hb] using h

end WP.V5.Spectral.SchulzeExact
