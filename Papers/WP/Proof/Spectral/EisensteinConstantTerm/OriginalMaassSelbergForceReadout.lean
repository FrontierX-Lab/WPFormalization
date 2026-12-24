import Papers.WP.Proof.Spectral.EisensteinConstantTerm.MaassSelbergPhysicalBand
import Papers.WP.Proof.Spectral.EisensteinResidue.PhysicalCuspForcePairing
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.CutoffGraphGreenPair

/-! The graph pairing of the two original cutoff Eisenstein columns
has the exact sum of the physical cusp boundary terms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ComplexConjugate InnerProductSpace Interval

namespace WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.EisensteinResidue ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "V" => ActualPDE.L2Space Γ

private theorem continuousOn_incoming_defect_positive (s : ℂ) (T : ℝ) :
    ContinuousOn (incomingCuspRadialDefect s T) (Ioi (0:ℝ)) := by
  unfold incomingCuspRadialDefect complexLogHeightWave
  apply ((incomingCuspDefectConstant_continuous T).continuousOn.add
    (continuousOn_const.mul (incomingCuspDefectLinear_continuous T).continuousOn)).mul
  exact Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono (fun _ hy => hy.ne'))))

/-- The entire physical forcing sum for one original Eisenstein column
uses the exact incoming coefficient and its outgoing entries. -/
theorem original_cusp_force_column_inner
    (F : Fin C.count→ℂ→V) (s : ℂ) (j : Fin C.count) (β : Fin C.count→ℂ)
    {T : ℝ} (hT₀ : 0<T) (hT : ∀ i, C.height i<T)
    (hF : ∀ i z, (F i z : Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (w : V) (u : Q→ℂ) (hu : Continuous u) (hU : u=ᵐ[μ] (w:Q→ℂ))
    (m : Fin C.count→ℝ→ℂ) (hm : ∀ i, ContinuousOn (m i) (Ioi (0:ℝ)))
    (hM : ∀ i y (hy : y∈Icc T (T+1)),
      (∫ t in Icc (0:ℝ) 1,u (Cusps.horocyclePoint Γ (C.scaling i) t
        ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩))=m i y) :
    ⟪w,F j s+∑ i,β i • F i (1-s)⟫_ℂ =
      ∑ i,∫ y in T..T+1,
        conj (m i y)*((if i=j then 1 else 0)*incomingCuspRadialDefect s T y+
          β i*incomingCuspRadialDefect (1-s) T y)*((1/y^2:ℝ):ℂ) := by
  classical
  let G (i : Fin C.count) (z : ℂ) (y : ℝ) :=
    conj (m i y)*incomingCuspRadialDefect z T y*((1/y^2:ℝ):ℂ)
  have hSub : uIcc T (T+1)⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
    exact fun _ hy => hT₀.trans_le hy.1
  have hDen : ContinuousOn (fun y : ℝ => (1/y^2:ℝ)) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn (fun y hy => pow_ne_zero _ hy.ne')
  have hInt (i : Fin C.count) (z : ℂ) : IntervalIntegrable (G i z) volume T (T+1) :=
    ((((Complex.continuous_conj.comp_continuousOn (hm i)).mul (continuousOn_incoming_defect_positive z T)).mul
      (Complex.continuous_ofReal.comp_continuousOn hDen)).mono hSub).intervalIntegrable
  have hRow (i : Fin C.count) (z : ℂ) : ⟪w,F i z⟫_ℂ=∫ y in T..T+1,G i z y := by
    rw [original_physical_cusp_force_inner_band_mean Γ C i z (hT i) w (F i z) u hu hU (hF i z) (m i) (hM i),
      intervalIntegral.integral_of_le (le_add_of_nonneg_right zero_le_one),integral_Icc_eq_integral_Ioc]
  have hSum (i : Fin C.count) :
      (∫ y in T..T+1,
        conj (m i y)*((if i=j then 1 else 0)*incomingCuspRadialDefect s T y+
          β i*incomingCuspRadialDefect (1-s) T y)*((1/y^2:ℝ):ℂ)) =
      (if i=j then (1:ℂ) else 0)*(∫ y in T..T+1,G i s y)+
        β i*(∫ y in T..T+1,G i (1-s) y) := by
    rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_add ((hInt i s).const_mul _) ((hInt i (1-s)).const_mul _)]
    apply intervalIntegral.integral_congr
    intro y _
    dsimp [G]
    ring
  rw [inner_add_right,inner_sum,hRow j s]
  simp_rw [inner_smul_right,hRow,hSum]
  rw [Finset.sum_add_distrib]
  simp only [ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_pos]

/-- The genuine two-column Green identity after removing the original
physical seam mass. All force terms are the actual physical forcing. -/
theorem original_maass_selberg_column_pair
    (hG : GraphSingleValued (closedDifferentialGraph Γ))
    (F : Fin C.count→ℂ→V) (s t : ℂ) (j : Fin C.count) (β γ : Fin C.count→ℂ)
    {T : ℝ} (hT₀ : 0<T) (hT : ∀ i, C.height i<T)
    (hF : ∀ i z, (F i z : Q→ℂ)=ᵐ[μ] explicitActualCuspForce Γ C i z T)
    (u v : V) (U V₀ : Q→ℂ) (hU : Continuous U) (hV : Continuous V₀)
    (hUrep : U=ᵐ[μ] (u:Q→ℂ)) (hVrep : V₀=ᵐ[μ] (v:Q→ℂ))
    (hu : (u,(s*(1-s)) • u-(F j s+∑ i,β i • F i (1-s)))∈(laplacian Γ hG).graph)
    (hv : (v,(t*(1-t)) • v-(F j t+∑ i,γ i • F i (1-t)))∈(laplacian Γ hG).graph) :
    let a (i : Fin C.count) : ℂ := if i=j then 1 else 0
    let ξ (y : ℝ) := 1-Real.smoothTransition (y-T)
    let M (i : Fin C.count) := maassSelbergHeightWaves s (a i) (β i)
    let N (i : Fin C.count) := maassSelbergHeightWaves t (a i) (γ i)
    let M₁ (i : Fin C.count) := maassSelbergHeightWavesDerivative s (a i) (β i)
    let N₁ (i : Fin C.count) := maassSelbergHeightWavesDerivative t (a i) (γ i)
    (∀ i y (hy : y∈Icc T (T+1)), (∫ x in Icc (0:ℝ) 1,U (Cusps.horocyclePoint Γ (C.scaling i) x
        ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩))=(ξ y:ℂ)*M i y) →
    (∀ i y (hy : y∈Icc T (T+1)), (∫ x in Icc (0:ℝ) 1,V₀ (Cusps.horocyclePoint Γ (C.scaling i) x
        ⟨y,(C.height_pos i).trans ((hT i).trans_le hy.1)⟩))=(ξ y:ℂ)*N i y) →
    (s*(1-s)-conj (t*(1-t)))*(⟪v,u⟫_ℂ-∑ i,∫ y in T..T+1,
        ((ξ y)^2*(1/y^2):ℝ) • (conj (N i y)*M i y)) =
      -(∑ i,(conj (N i T)*M₁ i T-conj (N₁ i T)*M i T)) := by
  classical
  intro a ξ M N M₁ N₁ hMeanU hMeanV
  let D := s*(1-s)-conj (t*(1-t))
  let F₁ (i : Fin C.count) (y : ℝ) := a i*incomingCuspRadialDefect s T y+β i*incomingCuspRadialDefect (1-s) T y
  let F₂ (i : Fin C.count) (y : ℝ) := a i*incomingCuspRadialDefect t T y+γ i*incomingCuspRadialDefect (1-t) T y
  let A (i : Fin C.count) (y : ℝ) := conj ((ξ y:ℂ)*N i y)*F₁ i y*((1/y^2:ℝ):ℂ)
  let B (i : Fin C.count) (y : ℝ) := conj ((ξ y:ℂ)*M i y)*F₂ i y*((1/y^2:ℝ):ℂ)
  let S (i : Fin C.count) (y : ℝ) := ((ξ y)^2*(1/y^2):ℝ) • (conj (N i y)*M i y)
  let W (i : Fin C.count) := conj (N i T)*M₁ i T-conj (N₁ i T)*M i T
  have hξC : Continuous ξ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const))
  have hMC (i : Fin C.count) : ContinuousOn (M i) (Ioi (0:ℝ)) :=
    fun y hy => (maass_selberg_height_waves_derivative s (a i) (β i) hy).1.continuousAt.continuousWithinAt
  have hNC (i : Fin C.count) : ContinuousOn (N i) (Ioi (0:ℝ)) :=
    fun y hy => (maass_selberg_height_waves_derivative t (a i) (γ i) hy).1.continuousAt.continuousWithinAt
  have hA : ⟪v,F j s+∑ i,β i • F i (1-s)⟫_ℂ = ∑ i,∫ y in T..T+1,A i y :=
    original_cusp_force_column_inner Γ C F s j β hT₀ hT hF v V₀ hV hVrep _
      (fun i => (Complex.continuous_ofReal.comp hξC).continuousOn.mul (hNC i)) hMeanV
  have hB : ⟪u,F j t+∑ i,γ i • F i (1-t)⟫_ℂ = ∑ i,∫ y in T..T+1,B i y :=
    original_cusp_force_column_inner Γ C F t j γ hT₀ hT hF u U hU hUrep _
      (fun i => (Complex.continuous_ofReal.comp hξC).continuousOn.mul (hMC i)) hMeanU
  have hI : uIcc T (T+1)⊆Ioi (0:ℝ) := by
    rw [uIcc_of_le (le_add_of_nonneg_right zero_le_one)]
    exact fun _ hy => hT₀.trans_le hy.1
  have hDen : ContinuousOn (fun y : ℝ => (1/y^2:ℝ)) (Ioi 0) :=
    continuousOn_const.div (continuous_id.pow 2).continuousOn (fun y hy => pow_ne_zero _ hy.ne')
  have hF₁C (i : Fin C.count) : ContinuousOn (F₁ i) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_incoming_defect_positive s T)).add
      (continuousOn_const.mul (continuousOn_incoming_defect_positive (1-s) T))
  have hF₂C (i : Fin C.count) : ContinuousOn (F₂ i) (Ioi 0) :=
    (continuousOn_const.mul (continuousOn_incoming_defect_positive t T)).add
      (continuousOn_const.mul (continuousOn_incoming_defect_positive (1-t) T))
  have hAI (i : Fin C.count) : IntervalIntegrable (A i) volume T (T+1) :=
    ((((Complex.continuous_conj.comp_continuousOn
      ((Complex.continuous_ofReal.comp hξC).continuousOn.mul (hNC i))).mul (hF₁C i)).mul
        (Complex.continuous_ofReal.comp_continuousOn hDen)).mono hI).intervalIntegrable
  have hBC (i : Fin C.count) : ContinuousOn (B i) (Ioi 0) :=
    ((Complex.continuous_conj.comp_continuousOn
      ((Complex.continuous_ofReal.comp hξC).continuousOn.mul (hMC i))).mul (hF₂C i)).mul
      (Complex.continuous_ofReal.comp_continuousOn hDen)
  have hBI (i : Fin C.count) : IntervalIntegrable (B i) volume T (T+1) :=
    ((hBC i).mono hI).intervalIntegrable
  have hBI' (i : Fin C.count) : IntervalIntegrable (fun y => conj (B i y)) volume T (T+1) :=
    ((Complex.continuous_conj.comp_continuousOn (hBC i)).mono hI).intervalIntegrable
  have hBar (i : Fin C.count) : conj (∫ y in T..T+1,B i y)=∫ y in T..T+1,conj (B i y) :=
    ((Complex.conjCLE : ℂ→L[ℝ]ℂ).intervalIntegral_comp_comm (hBI i)).symm
  have hS := cutoff_graph_green_pair (laplacian Γ hG) (laplacian_selfAdjoint Γ hG)
    (s*(1-s)) (t*(1-t)) u v (F j s+∑ i,β i • F i (1-s))
    (F j t+∑ i,γ i • F i (1-t)) hu hv
  have hConj : ⟪F j t+∑ i,γ i • F i (1-t),u⟫_ℂ =
      conj (⟪u,F j t+∑ i,γ i • F i (1-t)⟫_ℂ) := (inner_conj_symm _ _).symm
  rw [hA,hConj,hB,map_sum] at hS
  simp_rw [hBar] at hS
  change D*⟪v,u⟫_ℂ= (∑ i,∫ y in T..T+1,A i y)-∑ i,∫ y in T..T+1,conj (B i y) at hS
  have hOne (i : Fin C.count) : ((∫ y in T..T+1,A i y)-(∫ y in T..T+1,conj (B i y)))-
      D*(∫ y in T..T+1,S i y)= -W i := by
    rw [←intervalIntegral.integral_sub (hAI i) (hBI' i)]
    have he : (∫ y in T..T+1,A i y-conj (B i y)) =
        ∫ y in T..T+1,(conj ((ξ y:ℂ)*N i y)*F₁ i y-conj (F₂ i y)*((ξ y:ℂ)*M i y))*((1/y^2:ℝ):ℂ) := by
      apply intervalIntegral.integral_congr
      intro y _
      dsimp [A,B]
      simp only [map_mul,Complex.conj_ofReal,starRingEnd_self_apply]
      ring
    rw [he]
    exact maass_selberg_physical_band_boundary s t (a i) (β i) (a i) (γ i) hT₀
  change D*(⟪v,u⟫_ℂ-∑ i,∫ y in T..T+1,S i y)= -∑ i,W i
  rw [mul_sub,hS,Finset.mul_sum,←Finset.sum_sub_distrib,←Finset.sum_sub_distrib,←Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl (fun i _ => hOne i)

end WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
