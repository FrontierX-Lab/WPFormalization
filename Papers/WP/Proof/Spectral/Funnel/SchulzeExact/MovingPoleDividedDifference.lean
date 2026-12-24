import Papers.WP.Proof.Analysis.ParameterTaylor
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Removing the genuine simple pole can be done jointly in the waist
and spectral variable after the relative end trace is formed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Filter Metric MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

variable {P : Type*} [TopologicalSpace P] [FirstCountableTopology P] [LocallyCompactSpace P]

/-- Joint continuity of a holomorphic family on an open domain gives
joint continuity of its spectral derivative throughout that domain. -/
theorem continuous_local_holomorphic_parameter_derivative (V : Set ℂ) (hV : IsOpen V)
    (F : P → ℂ → ℂ) (hF : ContinuousOn (fun p : P × ℂ => F p.1 p.2) (Prod.snd ⁻¹' V))
    (hA : ∀ p, AnalyticOnNhd ℂ (F p) V) :
    Continuous (fun p : P × V => deriv (F p.1) p.2.val) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds p.2.property)
  let U := ball p.2.val (r/2)
  let R := r/2
  letI : LocallyCompactSpace U := (isOpen_ball (x := p.2.val) (ε := r/2)).isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hR : 0 < R := half_pos hr
  have hIn (w : U) (ζ : ℂ) (hζ : ζ ∈ closedBall 0 R) : w.val + ζ ∈ V := by
    apply hBall
    rw [mem_ball,dist_eq_norm]
    have hw := mem_ball.mp w.property
    have hζnorm : ‖ζ‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hζ
    calc
      _ = ‖(w.val-p.2.val)+ζ‖ := by congr 1; ring
      _ ≤ ‖w.val-p.2.val‖+‖ζ‖ := norm_add_le _ _
      _ < r := by rw [dist_eq_norm] at hw; dsimp only [U,R] at hw hζnorm; linarith
  let G (q : P × U) (ζ : ℂ) := F q.1 (q.2.val+ζ)
  have hGDiff (q : P × U) : DifferentiableOn ℂ (G q) (closedBall 0 R) := by
    intro ζ hζ
    have h := ((hA q.1) _ (hIn q.2 ζ hζ)).differentiableAt
    exact (h.comp ζ ((differentiableAt_const q.2.val).add differentiableAt_id)).differentiableWithinAt
  have hG : Continuous (fun q : (P × U) × closedBall (0 : ℂ) R => G q.1 q.2.val) := by
    let f (q : (P × U) × closedBall (0 : ℂ) R) : P × ℂ := (q.1.1,q.1.2.val+q.2.val)
    have hf : Continuous f := by unfold f; fun_prop
    exact hF.comp_continuous hf (fun q => hIn q.1.2 q.2.val q.2.property)
  have hd := WP.Analysis.parameter_coeff_continuous G R hR hGDiff hG 1
  have hEq : (fun q : P × U => WP.coeff (G q) 1) = fun q => deriv (F q.1) q.2.val := by
    funext q
    have h0 : (0 : ℂ) ∈ closedBall 0 R := mem_closedBall_self hR.le
    have hZD := ((hA q.1) _ (hIn q.2 0 h0)).differentiableAt
    have hAt := hZD.hasDerivAt.comp 0 ((hasDerivAt_id (0 : ℂ)).const_add q.2.val)
    simp only [add_zero,mul_one] at hAt
    change HasDerivAt (G q) (deriv (F q.1) q.2.val) 0 at hAt
    simpa only [WP.coeff,iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,div_one] using hAt.deriv
  rw [hEq] at hd
  let K : Set (P × V) := {q | q.2.val ∈ U}
  have hKOpen : IsOpen K := isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)
  have hp : p ∈ K := mem_ball_self hR
  have hLocal : ContinuousOn (fun q : P × V => deriv (F q.1) q.2.val) K := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g (q : K) : P × U := (q.val.1,⟨q.val.2.val,q.property⟩)
    have hg : Continuous g := (continuous_fst.comp continuous_subtype_val).prodMk
      (((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).subtype_mk _)
    exact hd.comp hg
  exact (hLocal p hp).continuousAt (hKOpen.mem_nhds hp)

/-- The derivative-valued correction at the genuine moving pole is the
joint continuous extension of its exact off-pole difference quotient. -/
theorem continuous_moving_spectral_dslope (V : Set ℂ) (hV : IsOpen V) (hConv : Convex ℝ V)
    (F : P → ℂ → ℂ) (hF : ContinuousOn (fun p : P × ℂ => F p.1 p.2) (Prod.snd ⁻¹' V))
    (hA : ∀ p, AnalyticOnNhd ℂ (F p) V)
    (c : P → V) (hc : Continuous c) :
    Continuous (fun p : P × V => dslope (F p.1) (c p.1).val p.2.val) := by
  let d (q : P × V) := deriv (F q.1) q.2.val
  have hd : Continuous d := continuous_local_holomorphic_parameter_derivative V hV F hF hA
  let C (q : P × V) := (c q.1).val
  let w (q : P × V) := q.2.val - C q
  let X (q : P × V) (t : ℝ) := C q + (t : ℂ)*w q
  have hX (q : P × V) (t : ℝ) (ht : t ∈ Icc 0 1) : X q t ∈ V := by
    have h := hConv (c q.1).property q.2.property
      (show 0 ≤ 1-t by linarith [ht.2]) ht.1 (show 1-t+t = 1 by ring)
    convert h using 1
    dsimp only [X,w,C,Complex.real_smul]
    push_cast
    ring
  let clamp (t : ℝ) := max 0 (min 1 t)
  have hClamp (t : ℝ) : clamp t ∈ Icc 0 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have hClampId (t : ℝ) (ht : t ∈ Icc 0 1) : clamp t = t := by
    simp only [clamp,min_eq_right ht.2,max_eq_right ht.1]
  let J (q : P × V) (t : ℝ) := deriv (F q.1) (X q (clamp t))
  have hJ : Continuous (Function.uncurry J) := by
    let e (r : (P × V) × ℝ) : P × V := (r.1.1,⟨X r.1 (clamp r.2),hX r.1 _ (hClamp _)⟩)
    have hCe : Continuous (fun r : (P × V) × ℝ => C r.1) :=
      (continuous_subtype_val.comp (hc.comp continuous_fst)).comp continuous_fst
    have hXe : Continuous (fun r : (P × V) × ℝ => X r.1 (clamp r.2)) := by
      have hClampC : Continuous clamp := by unfold clamp; fun_prop
      have ht : Continuous (fun r : (P × V) × ℝ => (clamp r.2 : ℂ)) :=
        Complex.continuous_ofReal.comp (hClampC.comp continuous_snd)
      exact hCe.add (ht.mul ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).sub hCe))
    have he : Continuous e := (continuous_fst.comp continuous_fst).prodMk
      (hXe.subtype_mk (fun r => hX r.1 _ (hClamp r.2)))
    exact hd.comp he
  have hInt := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hJ 0 1
  apply hInt.congr
  intro q
  by_cases he : q.2.val = C q
  · rw [show (c q.1).val = C q from rfl,he,dslope_same]
    simp only [J,X,w,he,sub_self,mul_zero,add_zero,intervalIntegral.integral_const,
      sub_zero,one_smul]
  · rw [dslope_of_ne _ he,slope_def_field]
    have hDeriv (t : ℝ) (ht : t ∈ Icc 0 1) :
        HasDerivAt (fun t => F q.1 (X q t)) (w q * J q t) t := by
      have hf := ((hA q.1) _ (hX q t ht)).differentiableAt.hasDerivAt
      have h₁ : HasDerivAt (fun z : ℂ => C q + z * w q) (w q) (t : ℂ) := by
        simpa only [one_mul,id_eq] using ((hasDerivAt_id (t : ℂ)).mul_const (w q)).const_add (C q)
      have h₂ := hf.comp (t : ℂ) h₁
      simpa only [Function.comp_def,J,hClampId t ht,mul_comm] using h₂.comp_ofReal
    have hJI : IntervalIntegrable (fun t => w q * J q t) volume 0 1 :=
      (continuous_const.mul (hJ.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _
    have hDiff := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t => F q.1 (X q t)) (a := (0:ℝ)) (b := 1)
      (fun t ht => hDeriv t (by simpa only [uIcc_of_le zero_le_one] using ht)) hJI
    rw [intervalIntegral.integral_const_mul] at hDiff
    simp only [X,Complex.ofReal_zero,Complex.ofReal_one,zero_mul,one_mul,add_zero,w,
      add_sub_cancel] at hDiff
    change (∫ t in (0:ℝ)..1, J q t) = (F q.1 q.2.val-F q.1 (C q))/(w q)
    exact (eq_div_iff (sub_ne_zero.mpr he)).mpr (by rw [mul_comm,hDiff])

end WP.V5.Spectral.SchulzeExact
