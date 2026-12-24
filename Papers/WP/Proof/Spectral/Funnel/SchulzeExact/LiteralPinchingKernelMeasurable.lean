import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PositiveLocalPinchingGreenRows

/-! The separated Green kernel in the fixed physical period cell is a
measurable scalar and normal kernel on the original product area space. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory

namespace WP.V5.Spectral.SchulzeExact

/-- Only the original compact transition band and the separated signed
model region enter the physical Green comparison. -/
def literalPinchingBandRows (z : ℂ) (ell A A₁ B : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℂ × ℂ :=
  if p.2.1 ∈ Icc A A₁ ∧ p.1.1 ≤ B then
    (pinchingSeparatedGreenRow z ell p.2.1 p.1.1 (p.2.2-p.1.2),
      pinchingSeparatedNormalRow z ell p.2.1 p.1.1 (p.2.2-p.1.2))
  else (0,0)

set_option maxHeartbeats 1200000 in
-- The two displacement branches use different open physical coordinates.
/-- Both physical rows are jointly measurable in the original input and
output coordinates, including the measure-zero waist and the dummy side. -/
theorem measurable_literal_pinching_band_rows (z : ℂ) (ell A A₁ B : ℝ)
    (hz : 1/2 < z.re) (he : 0 ≤ ell) (hA : 0 < A) (hAA : A ≤ A₁) (hBA : B < A) :
    Measurable (literalPinchingBandRows z ell A A₁ B) := by
  classical
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  let a (p : X) := p.2.1
  let b (p : X) := p.1.1
  let θ (p : X) := p.2.2-p.1.2
  let S : Set X := {p | a p ∈ Icc A A₁ ∧ b p ≤ B}
  let U : Set X := {p ∈ S | 0 < b p}
  let V : Set X := {p ∈ S | b p < 0 ∧ 0 < ell}
  have ha : Continuous a := continuous_fst.comp continuous_snd
  have hb : Continuous b := continuous_fst.comp continuous_fst
  have ht : Continuous θ := (continuous_snd.comp continuous_snd).sub (continuous_snd.comp continuous_fst)
  have hS : MeasurableSet S := (ha.measurable measurableSet_Icc).inter
    (measurableSet_le hb.measurable measurable_const)
  have hU : MeasurableSet U := hS.inter (measurableSet_lt measurable_const hb.measurable)
  have hV : MeasurableSet V := hS.inter ((measurableSet_lt hb.measurable measurable_const).inter
    (measurableSet_lt (f := fun _ : X => (0 : ℝ)) (g := fun _ : X => ell) measurable_const measurable_const))
  let ξ (n : ℤ) (p : X) := (n : ℝ)+θ p
  let σ (n : ℤ) (a b θ : ℝ) := if 0 < b then sameSideCylinderDisplacement ell a b ((n : ℝ)+θ)
    else acrossWaistAreaDisplacement ell a (-b) ((n : ℝ)+θ)
  let G (n : ℤ) (p : X) := freeHyperbolicResolventKernel z (σ n (a p) (b p) (θ p))
  let N (n : ℤ) (p : X) := deriv (fun x => σ n x (b p) (θ p)) (a p)
  let D (n : ℤ) (p : X) := (N n p : ℂ)*deriv (freeHyperbolicResolventKernel z) (σ n (a p) (b p) (θ p))
  have hPos (n : ℤ) (p : X) (hp : p ∈ S) (hAct : 0 < b p ∨ 0 < ell) :
      0 < σ n (a p) (b p) (θ p) := by
    rcases he.eq_or_lt with h | h
    · have hb₀ : 0 < b p := hAct.resolve_right (by rw [← h]; exact lt_irrefl _)
      have ha₀ : 0 < a p := hA.trans_le hp.1.1
      have hab : b p < a p := (hp.2.trans_lt hBA).trans_le hp.1.1
      simp only [σ,ite_eq_left hb₀,← h,sameSideCylinderDisplacement_zero_formula _ _ _ ha₀ hb₀]
      exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_pos (sub_pos.mpr hab)) (mul_pos ha₀ hb₀))
        (by positivity)
    · obtain ⟨c,hc,_,_,hQ⟩ := positive_local_pinching_displacement ell ell A A₁ (max B 0)
        h le_rfl hA hAA (le_max_right _ _) (max_lt hBA hA)
      exact (by positivity : 0 < c*(1+|b p|)*(1+ξ n p^2)).trans_le
        (hQ ell (a p) (b p) (ξ n p) le_rfl le_rfl hp.1.1 hp.1.2 (hp.2.trans (le_max_left _ _))).1
  have hU' (n : ℤ) : ContinuousOn (fun p => σ n (a p) (b p) (θ p)) U ∧ ContinuousOn (N n) U := by
    let P (p : X) := (ell,a p,b p,ξ n p)
    have hP : Continuous P := continuous_const.prodMk (ha.prodMk (hb.prodMk (continuous_const.add ht)))
    have hm : MapsTo P U {p | 0 < p.2.1 ∧ 0 < p.2.2.1} := fun p hp =>
      ⟨hA.trans_le hp.1.1.1,hp.2⟩
    refine ⟨(continuousOn_sameSideCylinderDisplacement.comp hP.continuousOn hm).congr ?_,
      (continuousOn_same_side_area_radial_response.comp hP.continuousOn hm).congr ?_⟩
    · intro p hp
      simp only [P,Function.comp_apply,σ,ξ,ite_eq_left hp.2]
    · intro p hp
      simpa only [N,P,Function.comp_apply,σ,ξ,ite_eq_left hp.2] using
        (same_side_area_radial_response_hasDerivAt ell (a p) (b p) (ξ n p) (hm hp).1 hp.2).deriv
  have hV' (n : ℤ) : ContinuousOn (fun p => σ n (a p) (b p) (θ p)) V ∧ ContinuousOn (N n) V := by
    let gn (p : X) := -b p
    let P (p : X) := Real.sqrt (ell^2+(a p)^2)
    let Q (p : X) := Real.sqrt (ell^2+(gn p)^2)
    let E (p : X) := Real.cosh (ell*ξ n p)
    have hg : Continuous gn := hb.neg
    have hP : Continuous P := Real.continuous_sqrt.comp (continuous_const.add (ha.pow 2))
    have hQ : Continuous Q := Real.continuous_sqrt.comp (continuous_const.add (hg.pow 2))
    have hE : Continuous E := Real.continuous_cosh.comp ((continuous_const.add ht).const_mul ell)
    have hp' : ∀ p ∈ V, P p ≠ 0 := fun p hp => (Real.sqrt_pos.mpr
      (add_pos_of_pos_of_nonneg (sq_pos_of_pos hp.2.2) (sq_nonneg _))).ne'
    have hC := (((((hP.mul hQ).mul hE).add (ha.mul hg)).div_const (ell^2)).sub
      (continuous_const : Continuous (fun _ : X => (1 : ℝ)))).const_mul 2
    have hN := (((((ha.continuousOn.div hP.continuousOn hp').mul hQ.continuousOn).mul
      hE.continuousOn).add hg.continuousOn).const_mul 2).div_const (ell^2)
    refine ⟨hC.continuousOn.congr ?_,hN.congr ?_⟩
    · intro p hp
      simp only [σ,ite_eq_right hp.2.1.not_gt,acrossWaistAreaDisplacement,P,Q,E,gn,ξ,
        Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
    · intro p hp
      simpa only [N,σ,ite_eq_right hp.2.1.not_gt,P,Q,E,gn,ξ,Pi.div_apply,Pi.add_apply,
        Pi.mul_apply] using
        (across_waist_area_displacement_hasDerivAt ell (a p) (-b p) (ξ n p) hp.2.2).deriv
  have hTerm {W : Set X} (n : ℤ) (hW : W ⊆ S)
      (hA' : ∀ p ∈ W, 0 < b p ∨ 0 < ell)
      (hC : ContinuousOn (fun p => σ n (a p) (b p) (θ p)) W ∧ ContinuousOn (N n) W) :
      ContinuousOn (G n) W ∧ ContinuousOn (D n) W := by
    let L (p : X) := (z,σ n (a p) (b p) (θ p))
    have hL : ContinuousOn L W := continuousOn_const.prodMk hC.1
    have hL' : MapsTo L W {p | 0 < p.1.re ∧ 0 < p.2} := fun p hp =>
      ⟨by linarith,hPos n p (hW hp) (hA' p hp)⟩
    have hG : ContinuousOn (G n) W := by
      change ContinuousOn ((fun q : ℂ × ℝ => freeHyperbolicResolventKernel q.1 q.2) ∘ L) W
      exact free_hyperbolic_resolvent_kernel_continuousOn.comp hL hL'
    have hR : ContinuousOn (fun p : X => deriv (freeHyperbolicResolventKernel z)
        (σ n (a p) (b p) (θ p))) W := by
      change ContinuousOn ((fun q : ℂ × ℝ => deriv (freeHyperbolicResolventKernel q.1) q.2) ∘ L) W
      exact free_hyperbolic_resolvent_radial_derivative_continuousOn.comp hL hL'
    have hC' : ContinuousOn (fun p : X => (N n p : ℂ)) W := Complex.continuous_ofReal.comp_continuousOn hC.2
    exact ⟨hG,hC'.mul hR⟩
  let F (n : ℤ) (p : X) : ℂ × ℂ :=
    if p ∈ U then (G n p,D n p) else if p ∈ V then (G n p,D n p) else (0,0)
  have hF (n : ℤ) : Measurable (F n) := by
    have h₁ := hTerm n (W := U) (fun _ hp => hp.1) (fun p hp => Or.inl hp.2) (hU' n)
    have h₂ := hTerm n (W := V) (fun _ hp => hp.1) (fun p hp => Or.inr hp.2.2) (hV' n)
    have hUₘ : Measurable (U.piecewise (fun p => (G n p,D n p)) (fun _ => (0,0))) :=
      (h₁.1.prodMk h₁.2).measurable_piecewise continuousOn_const hU
    have hVₘ : Measurable (V.piecewise (fun p => (G n p,D n p)) (fun _ => (0,0))) :=
      (h₂.1.prodMk h₂.2).measurable_piecewise continuousOn_const hV
    let M (p : X) := if p ∈ U then U.piecewise (fun p => (G n p,D n p)) (fun _ => (0,0)) p
      else V.piecewise (fun p => (G n p,D n p)) (fun _ => (0,0)) p
    have hM : Measurable M := Measurable.ite (p := fun p : X => p ∈ U) hU hUₘ hVₘ
    have hEq : F n = M := by
      funext p
      by_cases hp : p ∈ U
      · simp only [F,M,ite_eq_left hp,Set.piecewise_eq_of_mem _ _ _ hp]
      · simp only [F,M,ite_eq_right hp,Set.piecewise]
    rw [hEq]
    exact hM
  have hM : Measurable (fun p => ((∑' n, (F n p).1),(∑' n, (F n p).2))) :=
    (Measurable.tsum (fun n => measurable_fst.comp (hF n))).prodMk
      (Measurable.tsum (fun n => measurable_snd.comp (hF n)))
  convert hM using 1
  funext p
  by_cases hp : p ∈ S
  · have hpS : p.2.1 ∈ Icc A A₁ ∧ p.1.1 ≤ B := hp
    by_cases hb₀ : 0 < b p
    · simp only [literalPinchingBandRows,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
        F,G,D,N,σ,a,b,θ,ite_eq_left hpS,ite_eq_left hb₀,ite_eq_left (show p ∈ U from ⟨hp,hb₀⟩),
        sameSideCylinderNormalTerm]
    · by_cases hv : b p < 0 ∧ 0 < ell
      · simp only [literalPinchingBandRows,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
          F,G,D,N,σ,a,b,θ,ite_eq_left hpS,ite_eq_right hb₀,ite_eq_left hv,
          ite_eq_right (fun h : p ∈ U => hb₀ h.2),ite_eq_left (show p ∈ V from ⟨hp,hv⟩),
          acrossWaistNormalGreenTerm]
      · simp only [literalPinchingBandRows,pinchingSeparatedGreenRow,pinchingSeparatedNormalRow,
          F,a,b,ite_eq_left hpS,ite_eq_right hb₀,ite_eq_right hv,
          ite_eq_right (fun h : p ∈ U => hb₀ h.2),ite_eq_right (fun h : p ∈ V => hv h.2),tsum_zero]
  · have hpS : ¬(p.2.1 ∈ Icc A A₁ ∧ p.1.1 ≤ B) := hp
    simp only [literalPinchingBandRows,F,a,b,ite_eq_right hpS,
      ite_eq_right (fun h : p ∈ U => hp h.1),ite_eq_right (fun h : p ∈ V => hp h.1),tsum_zero]

end WP.V5.Spectral.SchulzeExact
