import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalMaassSelbergSharpTrace
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.OriginalScatteringReality
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CriticalFourierSeamBound
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualHeatConvergenceReduction

/-! The original nonnegative phase density is the leading part of the
literal squared sharp Eisenstein norm, uniformly in critical frequency. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate Matrix

namespace WP.V5.Stage1.RegularizedHeat

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open WP.V5.Stage1.RegularizedHeat.CriticalScattering
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

/-- Every entry of the unchanged unitary critical scattering matrix has
absolute value at most one. -/
theorem original_critical_scattering_entry_bound
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E)
    (hArea : μ univ≠⊤) (r : ℝ) (i j : Fin C.count) :
    ‖scatteringMatrix Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I) i j‖≤1 := by
  let a := scatteringMatrix Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)
  have hU : aᴴ*a=1 := Matrix.mem_unitaryGroup_iff'.mp ((actual_critical_scattering Γ C E hE hArea).1 r).2
  have hEq := congrArg (fun m : Matrix (Fin C.count) (Fin C.count) ℂ => (m j j).re) hU
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.star_def,Matrix.one_apply_eq,
    Complex.re_sum,Complex.one_re] at hEq
  have hN (k : Fin C.count) : (conj (a k j)*a k j).re=‖a k j‖^2 := by
    rw [mul_comm,Complex.mul_conj,Complex.ofReal_re,Complex.sq_norm]
  simp_rw [hN] at hEq
  have h := Finset.single_le_sum (fun k _ => sq_nonneg ‖a k j‖) (Finset.mem_univ i)
  rw [hEq] at h
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using h)

/-- The squared sharp original norms differ from the nonnegative phase
density by at most a logarithmic physical height term, uniformly in the
nonzero real coordinate on the actual critical line. -/
theorem exists_original_sharp_phase_bound
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count→ℂ→Q→ℂ) (hE : EisensteinIdentification Γ C E) :
    ∃ N : ℕ, ∃ poles : Fin N→ℝ, ∃ base : ℝ, ∃ S : ℝ→ℝ,
      (∀ i,1/2<poles i ∧ poles i≤1) ∧ 0<base ∧ Continuous S ∧ (∀ r,0≤S r) ∧
      (∀ r : ℝ,-(actualScatteringLogDerivativeDensity Γ C E r).re=
        2*Real.log base+S r-∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2)) ∧
      let b (r : ℝ) := (scatteringMatrix Γ C E ((1/2:ℂ)+(r:ℂ)*Complex.I)).trace
      let P (r : ℝ) := 2*Real.log base-∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2)
      Continuous b ∧ DifferentiableAt ℝ b 0 ∧ (b 0).im=0 ∧
      (∀ r, ‖b r‖≤C.count) ∧ Continuous P ∧
      ∃ T₀ B M : ℝ, 1≤T₀ ∧ 0≤B ∧ 0≤M ∧ (∀ r, |P r|≤B) ∧
        (∀ r, ‖(r⁻¹:ℝ) • (b r-b 0)‖≤M) ∧ (∀ i,C.height i<T₀) ∧
        ∀ T≥T₀, ∀ r : ℝ,r≠0 →
          let t := (1/2:ℂ)+(r:ℂ)*Complex.I
          let A := ∑ j,∫ p,‖originalSharpEisenstein Γ C E j t T p‖^2 ∂μ
          A=2*(C.count:ℝ)*Real.log T+S r+P r+criticalFourierSeam b (2*Real.log T) r ∧
          |A-S r| ≤ B*(1+Real.log T) := by
  classical
  obtain ⟨N,poles,base,S,hP,_,hBase,hS,hS₀,hPhase⟩ :=
    Classical.actual_residual_pole_decomposition Γ C E hE hArea
  refine ⟨N,poles,base,S,hP,zero_lt_one.trans_le hBase,hS,hS₀,hPhase,?_⟩
  obtain ⟨T₀,hT₀,hNative,hSharp⟩ := exists_original_maass_selberg_sharp_trace Γ C hG hArea E hE
  let Φ := scatteringMatrix Γ C E
  let t (r : ℝ) := (1/2:ℂ)+(r:ℂ)*Complex.I
  let b (r : ℝ) := (Φ (t r)).trace
  have hEntry (i j : Fin C.count) (r : ℝ) :
      AnalyticAt ℂ (fun z => Φ z i j) (t r) :=
    ((actual_critical_scattering Γ C E hE hArea).1 r).1 i j
  let P (r : ℝ) := 2*Real.log base-∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2)
  have hb : Continuous b := by
    apply continuous_finsetSum _
    intro i hi
    apply continuous_iff_continuousAt.mpr
    intro r
    exact (hEntry i i r).continuousAt.comp (by dsimp [t]; fun_prop)
  have hB (r : ℝ) : ‖b r‖≤C.count := by
    change ‖∑ i, Φ (t r) i i‖≤_
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i : Fin C.count,(1:ℝ) :=
        Finset.sum_le_sum fun i _ => original_critical_scattering_entry_bound Γ C E hE hArea r i i
      _ = _ := by simp
  have hZero : (b 0).im=0 := by
    have ht := (actual_threshold_atom_reality_and_bounds Γ C E hE hArea).1
    change (-(((C.count:ℂ)-(Φ (1/2)).trace)/4)).im=0 at ht
    have he : t 0=(1/2:ℂ) := by simp [t]
    rw [show b 0=(Φ (1/2)).trace from congrArg (fun z => (Φ z).trace) he]
    simp [Complex.div_im,Complex.sub_im,Complex.neg_im,Complex.normSq_ofNat] at ht
    linarith
  have hBder : DifferentiableAt ℝ b 0 := by
    have hT : DifferentiableAt ℝ t 0 := by unfold t; fun_prop
    have hD (i : Fin C.count) :
        DifferentiableAt ℝ (fun r => Φ (t r) i i) 0 :=
      ((hEntry i i 0).differentiableAt.restrictScalars ℝ).comp 0 hT
    exact DifferentiableAt.fun_sum fun i _ => hD i
  obtain ⟨M,hM,hSlope⟩ := bounded_scattering_trace_slope b (deriv b 0) hBder.hasDerivAt
    (C.count:ℝ) (Nat.cast_nonneg _) hB
  let K := ∑ i : Fin N, 2/(poles i-1/2)
  have hK : 0≤K := Finset.sum_nonneg fun i _ => div_nonneg (by norm_num) (sub_pos.mpr (hP i).1).le
  let B := 4*(C.count:ℝ)+M+|2*Real.log base|+K
  have hPole (i : Fin N) (r : ℝ) : 0≤2*(poles i-1/2)/((poles i-1/2)^2+r^2) ∧
      2*(poles i-1/2)/((poles i-1/2)^2+r^2)≤2/(poles i-1/2) := by
    let c := poles i-1/2
    have hc : 0<c := sub_pos.mpr (hP i).1
    have hp : 0<c^2+r^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hc) (sq_nonneg _)
    refine ⟨div_nonneg (by positivity) hp.le,?_⟩
    apply (div_le_div_iff₀ hp hc).mpr
    change (2:ℝ)*c*c≤2*(c^2+r^2)
    nlinarith only [sq_nonneg r]
  have hPole₀ (r : ℝ) : 0≤∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2) :=
    Finset.sum_nonneg fun i _ => (hPole i r).1
  have hPoleK (r : ℝ) : (∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2))≤K :=
    Finset.sum_le_sum fun i _ => (hPole i r).2
  have hPc : Continuous P := by
    apply continuous_const.sub
    apply continuous_finsetSum _
    intro i hi
    apply continuous_const.div (by fun_prop)
    intro r
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr (hP i).1)) (sq_nonneg r)).ne'
  have hPB (r : ℝ) : |P r|≤B := by
    have h := abs_sub_le (2*Real.log base) (0:ℝ)
      (∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2))
    change |2*Real.log base-∑ i,2*(poles i-1/2)/((poles i-1/2)^2+r^2)|≤B
    apply h.trans
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hPole₀ r)]
    dsimp only [B]
    linarith only [hPoleK r,hM,Nat.cast_nonneg (α:=ℝ) C.count]
  refine ⟨hb,hBder,hZero,hB,hPc,T₀,B,M,hT₀,by dsimp [B]; positivity,hM,hPB,hSlope,hNative,?_⟩
  intro T hT r hr z A
  have hLog : 0≤Real.log T := Real.log_nonneg (hT₀.trans hT)
  have ho := critical_fourier_seam_abs_le b M (C.count:ℝ) hM (hB 0) hSlope hZero (2*Real.log T) r
  rw [abs_of_nonneg (by positivity : 0≤2*Real.log T)] at ho
  have h := congrArg Complex.re (hSharp T hT r hr).2
  change ((A:ℝ):ℂ).re=_ at h
  have hoEq : (((conj ((Φ (t r)).trace))*Complex.exp ((2*t r-1)*(Real.log T:ℂ))-
      (Φ (t r)).trace*Complex.exp ((1-2*t r)*(Real.log T:ℂ)))/(2*t r-1)).re =
      criticalFourierSeam b (2*Real.log T) r := by
    have hz : 2*t r-1=2*(r:ℂ)*Complex.I := by dsimp [t]; ring
    have hz' : 1-2*t r=-(2*(r:ℂ)*Complex.I) := by dsimp [t]; ring
    unfold criticalFourierSeam
    rw [hz,hz']
    have he : (2*(r:ℂ)*Complex.I)*(Real.log T:ℂ)=((2*Real.log T*r:ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    have he' : -(2*(r:ℂ)*Complex.I)*(Real.log T:ℂ)=-((2*Real.log T*r:ℝ):ℂ)*Complex.I := by
      push_cast
      ring
    rw [he,he']
  simp only [Complex.ofReal_re,Complex.add_re,Complex.sub_re] at h
  rw [hoEq] at h
  have hPh := hPhase r
  have hEq : A=2*(C.count:ℝ)*Real.log T+S r+P r+criticalFourierSeam b (2*Real.log T) r := by
    change A=_ at h
    dsimp only [P]
    have hTwo : (2:ℂ).re=(2:ℝ) := by norm_num
    simp only [actualScatteringLogDerivativeDensity,Complex.mul_re,Complex.mul_im,Complex.natCast_re,
      Complex.natCast_im,Complex.ofReal_re,Complex.ofReal_im,hTwo,mul_zero,zero_mul,sub_zero] at h
    linarith only [h,hPh]
  refine ⟨hEq,?_⟩
  have hAbs := abs_le.mp ho
  rw [abs_le]
  have hAS := abs_nonneg (2*Real.log base)
  have hUp := le_abs_self (2*Real.log base)
  have hLow := neg_abs_le (2*Real.log base)
  have hp₀ := hPole₀ r
  have hpK := hPoleK r
  have hLogP := mul_nonneg hAS hLog
  have hLogM := mul_nonneg hM hLog
  have hLogK := mul_nonneg hK hLog
  have hCount := Nat.cast_nonneg (α:=ℝ) C.count
  have hLogC := mul_nonneg hCount hLog
  dsimp only [P] at hEq
  constructor <;> (dsimp only [B]; nlinarith only [hEq,hAbs.1,hAbs.2,hp₀,hpK,hM,hK,
    hAS,hUp,hLow,hLogP,hLogM,hLogK,hCount,hLogC])

end WP.V5.Stage1.RegularizedHeat
