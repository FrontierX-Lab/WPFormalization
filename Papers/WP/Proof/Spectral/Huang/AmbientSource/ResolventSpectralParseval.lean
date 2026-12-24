import Papers.WP.Proof.Spectral.Huang.AmbientSource.NativeContinuousMultiplier
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! The quadratic continuous calculus follows from ordinary isometric
spectral coefficients and their action under one bounded resolvent. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.AmbientSpectral

open Set Filter MeasureTheory Polynomial
open scoped CStarAlgebra NNReal

private theorem spectral_polynomial_coefficients
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (ν : Measure Ω) (R : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] Lp ℂ 2 ν) (s : Ω → ℝ)
    (hR : ∀ x : H, ((J (R x) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => (s t:ℂ)*J x t) (q : Polynomial ℝ) (v : H) :
    ((J (aeval R q v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν] fun t => ((q.eval (s t):ℝ):ℂ)*J v t := by
  have hp (k : ℕ) : ((J ((R^k) v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => ((s t:ℂ)^k)*J v t := by
    induction k with
    | zero => simp
    | succ k hk =>
      rw [pow_succ',mul_apply_eq_comp]
      filter_upwards [hR ((R^k) v),hk] with t ht hs
      rw [ht,hs,pow_succ',mul_assoc]
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    simp only [map_add,add_apply,Polynomial.eval_add]
    filter_upwards [Lp.coeFn_add (J (aeval R q₁ v)) (J (aeval R q₂ v)),h₁,h₂]
      with t ht ht₁ ht₂
    rw [ht,Pi.add_apply,ht₁,ht₂,Complex.ofReal_add,add_mul]
  | monomial k c =>
    simp only [aeval_monomial,mul_apply_eq_comp,
      Polynomial.eval_monomial,Algebra.algebraMap_eq_smul_one,Complex.ofReal_mul,
      Complex.ofReal_pow]
    change ((J ((c:ℂ) • (R^k) v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => ((c:ℂ)*(s t:ℂ)^k)*J v t
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (c:ℂ) (J ((R^k) v)),hp k] with t ht hs
    rw [ht,Pi.smul_apply,smul_eq_mul,hs,mul_assoc]

/-- The polynomial calculus intertwines the ordinary spectral
coefficients with pointwise polynomial multiplication. -/
theorem spectral_polynomial_intertwining
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [MeasurableSpace Ω]
    (ν : Measure Ω) (R : H →L[ℂ] H) (J : H →ₗᵢ[ℂ] Lp ℂ 2 ν) (s : Ω → ℝ)
    (hR : ∀ x : H, ((J (R x) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => (s t:ℂ)*J x t) (q : Polynomial ℝ) (v : H) :
    ((J (aeval R q v) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν] fun t => ((q.eval (s t):ℝ):ℂ)*J v t :=
  spectral_polynomial_coefficients ν R J s hR q v

/-- A normalized spectral coefficient isometry intertwining the resolvent
at the same spectral parameter gives its continuous quadratic calculus. -/
theorem quadratic_cfc_of_resolvent_spectral_coefficients
    {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [MeasurableSpace Ω] (ν : Measure Ω) (R : H →L[ℂ] H) (hR : IsSelfAdjoint R)
    (hr : spectrum ℝ R ⊆ Icc (0:ℝ) 1) (J : H →ₗᵢ[ℂ] Lp ℂ 2 ν)
    (s : Ω → Icc (0:ℝ) 1) (hs : Measurable s)
    (hJ : ∀ x : H, ((J (R x) : Lp ℂ 2 ν) : Ω → ℂ) =ᵐ[ν]
      fun t => ((s t).val:ℂ)*J x t) (f : ℝ → ℝ) (hf : Continuous f) (v : H) :
    inner ℂ v (cfc (p := IsSelfAdjoint) f R v) = ((∫ t, f (s t).val*‖J v t‖^2 ∂ν : ℝ):ℂ) := by
  let Y := Icc (0:ℝ) 1
  let : CompactSpace Y := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : C(spectrum ℝ R,Y) := ⟨Set.inclusion hr,continuous_subtype_val.subtype_mk _⟩
  let P := fun g : C(Y,ℝ) => g.comp e
  have hP : Continuous P := by
    apply (LipschitzWith.of_dist_le_mul (K := (1:ℝ≥0)) _).continuous
    intro g h
    simp only [NNReal.coe_one,one_mul,dist_eq_norm]
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    exact (g-h).norm_coe_le_norm (e x)
  let A := fun g : C(Y,ℝ) => inner ℂ v ((cfcHom hR (P g)) v)
  let D := fun t : Ω => ‖J v t‖^2
  have hDpos (t : Ω) : 0 ≤ D t := sq_nonneg _
  let B := fun g : C(Y,ℝ) => ((∫ t, g (s t)*D t ∂ν : ℝ):ℂ)
  have hA : Continuous A := by
    have h := (cfcHom_continuous hR).comp hP
    have hv : Continuous (fun g : C(Y,ℝ) => (cfcHom hR (P g)) v) :=
      (ContinuousLinearMap.apply ℂ H v).continuous.comp h
    exact continuous_const.inner hv
  have hD : Integrable D ν := by
    have hI := (L2.integrable_inner (𝕜 := ℂ) (J v) (J v)).norm
    simpa only [D,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _)]
      using hI
  have hInt (g : C(Y,ℝ)) : Integrable (fun t => g (s t)*D t) ν := by
    apply (hD.const_mul ‖g‖).mono'
      (((g.continuous.measurable.comp hs).aestronglyMeasurable).mul hD.aestronglyMeasurable)
    apply ae_of_all
    intro t
    change ‖g (s t)*D t‖ ≤ _
    rw [norm_mul,Real.norm_of_nonneg (hDpos t)]
    exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm (s t)) (hDpos t)
  have hB : Continuous B := by
    let m := ∫ t, D t ∂ν
    have hM : 0 ≤ m := integral_nonneg hDpos
    apply Complex.continuous_ofReal.comp
    apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal m) _).continuous
    intro g h
    rw [Real.coe_toNNReal m hM,Real.dist_eq,← integral_sub (hInt g) (hInt h),dist_eq_norm]
    calc
      _ ≤ ∫ t, ‖g (s t)*D t - h (s t)*D t‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ t, ‖g-h‖*D t ∂ν := by
        apply integral_mono (hInt g |>.sub (hInt h)).norm (hD.const_mul _)
        intro t
        change ‖g (s t)*D t-h (s t)*D t‖ ≤ _
        rw [← sub_mul,norm_mul,Real.norm_of_nonneg (hDpos t)]
        exact mul_le_mul_of_nonneg_right ((g-h).norm_coe_le_norm (s t)) (hDpos t)
      _ = _ := by rw [integral_const_mul,mul_comm]
  have hPoly (q : Polynomial ℝ) :
      A (Polynomial.toContinuousMapOnAlgHom Y q) = B (Polynomial.toContinuousMapOnAlgHom Y q) := by
    have he : cfcHom hR (P (Polynomial.toContinuousMapOnAlgHom Y q)) = aeval R q := by
      rw [← cfc_polynomial q R hR,cfc_apply _ R hR q.continuous.continuousOn]
      congr 1
    change inner ℂ v ((cfcHom hR (P (Polynomial.toContinuousMapOnAlgHom Y q))) v) =
      ((∫ t : Ω, q.eval (s t).val*D t ∂ν : ℝ):ℂ)
    rw [he,← J.inner_map_map v (aeval R q v),L2.inner_def,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [spectral_polynomial_coefficients ν R J (fun t => (s t).val) hJ q v]
      with t ht
    change inner ℂ (J v t) (J (aeval R q v) t) = _
    rw [ht,show ((q.eval (s t).val:ℝ):ℂ)*J v t = ((q.eval (s t).val:ℝ):ℂ) • J v t by rfl,
      inner_smul_right,inner_self_eq_norm_sq_to_K]
    change ((q.eval (s t).val:ℝ):ℂ)*((‖J v t‖:ℝ):ℂ)^2 = _
    rw [← Complex.ofReal_pow,← Complex.ofReal_mul]
  have hClosed : IsClosed {g : C(Y,ℝ) | A g = B g} := isClosed_eq hA hB
  have hDense : closure (Set.range (Polynomial.toContinuousMapOnAlgHom Y)) = univ := by
    rw [← polynomialFunctions_coe,← Subalgebra.topologicalClosure_coe,
      polynomialFunctions.topologicalClosure]
    rfl
  have hAll (g : C(Y,ℝ)) : A g = B g :=
    closure_minimal (range_subset_iff.mpr hPoly) hClosed (hDense.symm ▸ mem_univ g)
  let g : C(Y,ℝ) := ⟨fun x => f x.val,hf.comp continuous_subtype_val⟩
  rw [cfc_apply _ R hR hf.continuousOn]
  exact hAll g

end WP.V5.AmbientSpectral
