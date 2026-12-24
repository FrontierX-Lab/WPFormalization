import Papers.WP.Proof.Local.BorderedWP.TraceCoordinates.ProjectiveTripleSign
import Papers.WP.Proof.Geometry.HyperbolicPeriodicDiskCurves
import Papers.WP.Proof.Geometry.HyperbolicAxisClassification
import Papers.WP.Proof.Geometry.CollarEndpointMatrix

/-! Ideal endpoints tracked by actual periodic hyperbolic or parabolic paths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open scoped UpperHalfPlane MatrixGroups Topology
open Set Filter Complex Matrix

namespace WP.V5.Local.BorderedWP.TraceCoordinates

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicBoundary
open WP.Geometry.HyperbolicCollar (diagonal_val)
open WP.Geometry.HyperbolicModel.Axial.Classification WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem cayley_smul_tendsto_of_inv_coe_zero (A : SL(2,ℝ)) {X : Type*} {l : Filter X}
    (f : X → ℍ) (hf : Tendsto (fun x => (f x : ℂ)⁻¹) l (𝓝 0)) :
    Tendsto (fun x => cayley (A • f x)) l (𝓝 (axisCurve A 1)) := by
  let a : ℂ := (A 0 0 : ℂ) - I * A 1 0
  let b : ℂ := (A 0 1 : ℂ) - I * A 1 1
  let c : ℂ := (A 0 0 : ℂ) + I * A 1 0
  let d : ℂ := (A 0 1 : ℂ) + I * A 1 1
  have hC : c ≠ 0 := columnDenominator_ne_zero A 0
  have ht : Tendsto (fun x => (a + b * (f x : ℂ)⁻¹) / (c + d * (f x : ℂ)⁻¹)) l
      (𝓝 (a / c)) := by
    convert ((hf.const_mul b).const_add a).div ((hf.const_mul d).const_add c)
      (show c + d * 0 ≠ 0 by simpa using hC) using 1
    simp
  convert ht using 1
  · funext x
    rw [cayley_smul]
    change (a * (f x : ℂ) + b) / (c * (f x : ℂ) + d) = _
    have hz : (f x : ℂ) ≠ 0 := (f x).ne_zero
    calc
      _ = ((a * (f x : ℂ) + b) / (f x : ℂ)) /
          ((c * (f x : ℂ) + d) / (f x : ℂ)) := (div_div_div_cancel_right₀ hz _ _).symm
      _ = _ := by
        have hdv (u v : ℂ) : (u * (f x : ℂ) + v) / (f x : ℂ) = u + v * (f x : ℂ)⁻¹ := by
          rw [add_div, mul_div_cancel_right₀ _ hz]
          rfl
        rw [hdv, hdv]
  · rw [axisCurve_one_fraction]

private theorem unipotent_periodic_abs_re_atTop (s : ℝ) (hs : s ≠ 0)
    (G : C(ℝ,ℍ)) (hG : ∀ t, G (t+1) = unipotent s • G t) :
    Tendsto (fun t => |(G t).re|) atTop atTop := by
  let rem (t : ℝ) := (G t).re - t * s
  have hRem : Function.Periodic rem 1 := by
    intro t
    have he := congrArg UpperHalfPlane.re (hG t)
    rw [unipotent_smul] at he
    change (G (t+1)).re = s + (G t).re at he
    dsimp [rem]
    rw [he]
    ring
  have hc : Continuous rem :=
    (UpperHalfPlane.continuous_re.comp G.continuous).sub (continuous_id.mul_const _)
  obtain ⟨M,hM⟩ := (hRem.isBounded_of_continuous one_ne_zero hc).exists_norm_le
  have hM' (t : ℝ) : |(G t).re - t * s| ≤ M := by
    simpa only [Real.norm_eq_abs] using hM (rem t) (mem_range_self t)
  have ht : Tendsto (fun t : ℝ => -M + t * |s|) atTop atTop :=
    tendsto_atTop_add_const_left atTop (-M) (tendsto_id.atTop_mul_const (abs_pos.mpr hs))
  apply tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hh := abs_sub_abs_le_abs_sub (t*s) (G t).re
  rw [abs_sub_comm, abs_mul, abs_of_nonneg ht] at hh
  linarith only [hM' t, hh]

private theorem unipotent_periodic_cayley_atTop (s : ℝ) (hs : s ≠ 0)
    (G : C(ℝ,ℍ)) (hG : ∀ t, G (t+1) = unipotent s • G t) (P : SL(2,ℝ)) :
    Tendsto (fun t => cayley (P • G t)) atTop (𝓝 (axisCurve P 1)) := by
  have hn : Tendsto (fun t => ‖(G t : ℂ)‖) atTop atTop :=
    tendsto_atTop_mono (fun t => Complex.abs_re_le_norm (G t)) (unipotent_periodic_abs_re_atTop s hs G hG)
  apply cayley_smul_tendsto_of_inv_coe_zero
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_inv, Function.comp_def] using tendsto_inv_atTop_zero.comp hn

abbrev firstColumn (Q : SL(2,ℝ)) : PlaneVector := fun i => Q i 0

theorem firstColumn_ne_zero (Q : SL(2,ℝ)) : firstColumn Q ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have hd := Q.property
  rw [Matrix.det_fin_two] at hd
  change Q 0 0 = 0 at h0
  change Q 1 0 = 0 at h1
  simp [h0,h1] at hd

theorem axisCurve_one_projectiveCirclePoint (Q : SL(2,ℝ)) :
    axisCurve Q 1 = projectiveCirclePoint (firstColumn Q) := by
  rw [axisCurve_one_fraction]
  apply Complex.ext <;>
    simp only [projectiveCirclePoint, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add,
      Complex.normSq_apply, firstColumn, pow_two] <;>
    ring

private theorem firstColumn_eigen_of_normal (A Q D : SL(2,ℝ))
    (h : A = Q * D * Q⁻¹) (hD : D 1 0 = 0) :
    A.val.mulVec (firstColumn Q) = (D 0 0) • firstColumn Q := by
  have hAQ : A * Q = Q * D := by rw [h]; group
  have he := congrArg (fun B : SL(2,ℝ) => firstColumn B) hAQ
  ext i
  have hi := congrFun he i
  change (A.val * Q.val) i 0 = (Q.val * D.val) i 0 at hi
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hD, mul_zero, add_zero] at hi
  simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, firstColumn, Pi.smul_apply, smul_eq_mul, mul_comm]
    using hi

/-- A positive noncentral SL element gives a real fixed line whose actual periodically
translated paths converge to the corresponding ideal point in every common frame. -/
theorem exists_periodic_positive_endpoint (A : SL(2,ℝ))
    (hAt : 2 ≤ Matrix.trace A.val) (hNe : A ≠ 1) :
    ∃ (Q : SL(2,ℝ)) (slope : ℝ), 0 < slope ∧ A.val.mulVec (firstColumn Q) = slope • firstColumn Q ∧
      ((A = Q * diagonal (traceLength A) * Q⁻¹ ∧ 0 < traceLength A) ∨
        (∃ s : ℝ, s ≠ 0 ∧ A = Q * unipotent s * Q⁻¹)) ∧
      ∀ (G : C(ℝ,ℍ)) (P : SL(2,ℝ)),
        (∀ t, G (t+1) = A • G t) →
        Tendsto (fun t => cayley (P • G t)) atTop (𝓝 (axisCurve (P * Q) 1)) := by
  rcases lt_or_eq_of_le hAt with hAt | hAt
  · have hAbs : 2 < |Matrix.trace A.val| := by rwa [abs_of_pos (zero_lt_two.trans hAt)]
    let Q := conjugator A hAbs
    let D := diagonal (traceLength A)
    have hDA : A = Q * D * Q⁻¹ := by
      rcases conjugator_spec A hAbs with h | h
      · exact h
      · rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg, trace_conjugate] at hAt
        have hDiag : 0 < Matrix.trace D.val := by
          rw [diagonal_val, Matrix.trace_fin_two]
          exact add_pos (Real.exp_pos _) (inv_pos.mpr (Real.exp_pos _))
        linarith
    refine ⟨Q, Real.exp (traceLength A / 2), Real.exp_pos _, ?_, Or.inl ⟨hDA,traceLength_pos A hAbs⟩, ?_⟩
    · have hD : D 1 0 = 0 := by change D.val 1 0 = 0; rw [diagonal_val]; rfl
      exact firstColumn_eigen_of_normal A Q D hDA hD
    · intro G P hG
      convert periodicDiskCurve_atTop A hAbs G (P * Q) hG using 1
      funext t
      exact (periodicDiskCurve_change_frame A hAbs G P t).symm
  · obtain ⟨Q,s,hQ⟩ := normal_form_trace_two A hAt.symm
    have hs : s ≠ 0 := by
      intro ht
      apply hNe
      rw [hQ,ht]
      have he : unipotent 0 = 1 := by
        apply Subtype.ext
        ext i j
        fin_cases i <;> fin_cases j <;> simp [unipotent]
      rw [he, mul_one, mul_inv_cancel]
    refine ⟨Q,1,zero_lt_one,firstColumn_eigen_of_normal A Q (unipotent s) hQ rfl,Or.inr ⟨s,hs,hQ⟩,?_⟩
    intro G P hG
    let G' : C(ℝ,ℍ) := ⟨fun t => Q⁻¹ • G t, (Homeomorph.smul Q⁻¹).continuous.comp G.continuous⟩
    have hGp (t : ℝ) : G' (t+1) = unipotent s • G' t := by
      change Q⁻¹ • G (t+1) = unipotent s • (Q⁻¹ • G t)
      rw [hG,hQ]
      simp only [mul_smul, inv_smul_smul]
    convert unipotent_periodic_cayley_atTop s hs G' hGp (P * Q) using 1
    funext t
    change cayley (P • G t) = cayley ((P * Q) • (Q⁻¹ • G t))
    rw [mul_smul, smul_inv_smul]

#print axioms exists_periodic_positive_endpoint

end WP.V5.Local.BorderedWP.TraceCoordinates
