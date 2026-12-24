import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMovingFrameRowJets
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual moving hyperbolic cuff has a smooth axial normalization in
a neighborhood of each positive-length period. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Filter
open scoped Topology MatrixGroups
open WP.Geometry.HyperbolicModel.Axial

namespace WP.V5.Brownian.BC

/-- A literal smooth SL cuff word already diagonal at the base point
has a smooth moving determinant-one axis frame and positive period. -/
theorem actual_origin_fn_exists_smooth_axial_period
    (A : ℝ → SL(2, ℝ)) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hA₀ : A 0 = diagonal ℓ)
    (hA : ∀ i j, ContDiffAt ℝ 1 (fun t => A t i j) 0) :
    ∃ (E : ℝ → SL(2, ℝ)) (L : ℝ → ℝ),
      E 0 = 1 ∧ L 0 = ℓ ∧ ContDiffAt ℝ 1 L 0 ∧
      (∀ i j, ContDiffAt ℝ 1 (fun t => E t i j) 0) ∧
      (∀ᶠ t in 𝓝 0, 0 < L t ∧ A t = E t * diagonal (L t) * (E t)⁻¹) := by
  let a (t : ℝ) := A t 0 0
  let b (t : ℝ) := A t 0 1
  let c (t : ℝ) := A t 1 0
  let d (t : ℝ) := A t 1 1
  let T (t : ℝ) := a t+d t
  let Δ (t : ℝ) := (T t)^2-4
  let μ (t : ℝ) := (T t+Real.sqrt (Δ t))/2
  let ν (t : ℝ) := (T t-Real.sqrt (Δ t))/2
  let r (t : ℝ) := μ t-d t
  let K (t : ℝ) := (r t)^2+b t*c t
  let U (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![r t,-b t;c t,r t]
  let α := Real.exp (ℓ/2)
  have hα : 1 < α := Real.one_lt_exp_iff.mpr (by linarith)
  have hα' : 0 < α := lt_trans zero_lt_one hα
  have hβ : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have hGap : 0 < α-α⁻¹ := by linarith
  have ha₀ : a 0 = α := by
    change A 0 0 0 = _
    rw [hA₀]
    rfl
  have hb₀ : b 0 = 0 := by
    change A 0 0 1 = 0
    rw [hA₀]
    rfl
  have hc₀ : c 0 = 0 := by
    change A 0 1 0 = 0
    rw [hA₀]
    rfl
  have hd₀ : d 0 = α⁻¹ := by
    change A 0 1 1 = _
    rw [hA₀]
    rfl
  have hΔ₀ : Δ 0 = (α-α⁻¹)^2 := by
    dsimp only [Δ,T]
    rw [ha₀,hd₀]
    have hMul := mul_inv_cancel₀ hα'.ne'
    nlinarith only [hMul]
  have hΔpos : 0 < Δ 0 := by rw [hΔ₀]; positivity
  have hμ₀ : μ 0 = α := by
    dsimp only [μ,T]
    rw [hΔ₀,Real.sqrt_sq hGap.le,ha₀,hd₀]
    ring
  have hr₀ : r 0 = α-α⁻¹ := by simp only [r,hμ₀,hd₀]
  have hK₀ : K 0 = (α-α⁻¹)^2 := by simp only [K,hr₀,hb₀,zero_mul,add_zero]
  have hKpos : 0 < K 0 := by rw [hK₀]; positivity
  have hT : ContDiffAt ℝ 1 T 0 := (hA 0 0).add (hA 1 1)
  have hΔ : ContDiffAt ℝ 1 Δ 0 := (hT.pow 2).sub contDiffAt_const
  have hμ : ContDiffAt ℝ 1 μ 0 := (hT.add (hΔ.sqrt hΔpos.ne')).div_const 2
  have hr : ContDiffAt ℝ 1 r 0 := hμ.sub (hA 1 1)
  have hK : ContDiffAt ℝ 1 K 0 := (hr.pow 2).add ((hA 0 1).mul (hA 1 0))
  let L (t : ℝ) := 2*Real.log (μ t)
  have hL₀ : L 0 = ℓ := by
    dsimp only [L]
    rw [hμ₀,show α = Real.exp (ℓ/2) from rfl,Real.log_exp]
    ring
  have hL : ContDiffAt ℝ 1 L 0 := contDiffAt_const.mul (hμ.log (hμ₀.symm ▸ hα'.ne'))
  have hDet (t : ℝ) : (U t).det = K t := by
    simp [U,K,Matrix.det_fin_two,pow_two]
  have hNorm (t : ℝ) (ht : 0 < K t) :
      ((((Real.sqrt (K t))⁻¹ : ℝ) • U t).det) = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin,hDet,inv_pow,Real.sq_sqrt ht.le]
    exact inv_mul_cancel₀ ht.ne'
  let E (t : ℝ) : SL(2, ℝ) :=
    if ht : 0 < K t then ⟨(Real.sqrt (K t))⁻¹ • U t,hNorm t ht⟩ else 1
  have hNE : ∀ᶠ t in 𝓝 0,
      (E t).val = (Real.sqrt (K t))⁻¹ • U t := by
    filter_upwards [hK.continuousAt.eventually (lt_mem_nhds hKpos)] with t ht
    exact congrArg Subtype.val (dite_eq_left ht : E t = _)
  have hE₀ : E 0 = 1 := by
    apply Subtype.ext
    rw [hNE.self_of_nhds,hK₀,Real.sqrt_sq hGap.le]
    change (α-α⁻¹)⁻¹ • !![r 0,-b 0;c 0,r 0] = (1 : Matrix (Fin 2) (Fin 2) ℝ)
    rw [hr₀,hb₀,hc₀]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hGap.ne']
  have hE (i j : Fin 2) : ContDiffAt ℝ 1 (fun t => E t i j) 0 := by
    have hD (i' j' : Fin 2) : ContDiffAt ℝ 1 (fun t => U t i' j') 0 := by
      fin_cases i' <;> fin_cases j'
      · exact hr
      · exact (hA 0 1).neg
      · exact hA 1 0
      · exact hr
    have hScale : ContDiffAt ℝ 1 (fun t => (Real.sqrt (K t))⁻¹) 0 :=
      (hK.sqrt hKpos.ne').inv (Real.sqrt_pos.mpr hKpos).ne'
    apply (hScale.mul (hD i j)).congr_of_eventuallyEq
    filter_upwards [hNE] with t ht
    exact congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M i j) ht
  refine ⟨E,L,hE₀,hL₀,hL,hE,?_⟩
  have hNΔ := hΔ.continuousAt.eventually (lt_mem_nhds hΔpos)
  have hNMu : ∀ᶠ t in 𝓝 0, 1 < μ t := hμ.continuousAt.eventually
    (lt_mem_nhds (hμ₀.symm ▸ hα))
  filter_upwards [hNE,hNΔ,hNMu] with t hEt hD hMu
  have hMuPos : 0 < μ t := lt_trans zero_lt_one hMu
  have hlen : 0 < L t := mul_pos (by norm_num) (Real.log_pos hMu)
  refine ⟨hlen,?_⟩
  have hDetA : a t*d t-b t*c t = 1 := (Matrix.det_fin_two (A t).val).symm.trans (A t).det_coe
  have hSum : μ t+ν t = a t+d t := by dsimp [μ,ν,T]; ring
  have hProd : μ t*ν t = 1 := by
    have hSq := Real.sq_sqrt hD.le
    dsimp [μ,ν,Δ] at hSq ⊢
    nlinarith only [hSq]
  have hChar : (μ t-a t)*(μ t-d t) = b t*c t := by
    linear_combination
      -(hProd) + (μ t)*hSum + hDetA
  have hR : d t-ν t = μ t-a t := by linarith only [hSum]
  have hDiag : (diagonal (L t)).val = !![μ t,0;0,ν t] := by
    have hL' : Real.exp (L t/2) = μ t := by
      rw [show L t/2 = Real.log (μ t) by dsimp only [L]; ring,Real.exp_log hMuPos]
    have hInv : (μ t)⁻¹ = ν t := (eq_inv_of_mul_eq_one_right hProd).symm
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal,Matrix.SpecialLinearGroup.diag2,Matrix.SpecialLinearGroup.diag2n,
        hL',hInv]
  have hEigen : (A t).val * U t = U t * (diagonal (L t)).val := by
    rw [hDiag]
    have h₀₀ : a t*r t+b t*c t = r t*μ t := by
      dsimp only [r]
      nlinarith only [hChar]
    have h₀₁ : -(a t*b t)+b t*r t = -(b t*ν t) := by
      dsimp only [r]
      nlinarith only [congrArg (fun u => b t*u) hSum]
    have h₁₀ : c t*r t+d t*c t = c t*μ t := by
      dsimp only [r]
      ring
    have h₁₁ : -(c t*b t)+d t*r t = r t*ν t := by
      dsimp only [r]
      nlinarith only [hChar,congrArg (fun u => (μ t-d t)*u) hR]
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [U,Matrix.mul_apply,Fin.sum_univ_two,a,b,c,d] using h₀₀
    · simpa [U,Matrix.mul_apply,Fin.sum_univ_two,Fin.mk_one,a,b,c,d] using h₀₁
    · simpa [U,Matrix.mul_apply,Fin.sum_univ_two,Fin.mk_one,a,b,c,d] using h₁₀
    · simpa [U,Matrix.mul_apply,Fin.sum_univ_two,Fin.mk_one,a,b,c,d] using h₁₁
  have hSL : A t * E t = E t * diagonal (L t) := by
    apply Subtype.ext
    rw [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_mul,hEt,
      Matrix.mul_smul,Matrix.smul_mul,hEigen]
  exact eq_mul_inv_of_mul_eq hSL

end WP.V5.Brownian.BC
