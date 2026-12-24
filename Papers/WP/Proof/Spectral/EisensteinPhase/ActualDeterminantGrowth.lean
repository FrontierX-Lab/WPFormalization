import Papers.WP.Proof.Spectral.EisensteinPhase.PoleCorrectedGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.MiddleStripScatteringGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.InitialScatteringBound
import Papers.WP.Proof.Spectral.EisensteinPhase.RightScatteringRegularity

/-! The actual pole-corrected determinant has polynomial distance
growth on the right and uniform bounds in the original series region. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Filter MeasureTheory Metric
open scoped MatrixGroups UpperHalfPlane ENNReal Topology BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm

private theorem complex_det_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (K : ℝ)
    (hA : ∀ i j, ‖A i j‖≤K) :
    ‖A.det‖≤ (Fintype.card (Equiv.Perm (Fin n)):ℝ)*K^n := by
  classical
  rw [Matrix.det_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Equiv.Perm (Fin n), K^n := by
      apply Finset.sum_le_sum
      intro e _
      have hsign : ‖Equiv.Perm.sign e • ∏ i, A (e i) i‖=‖∏ i,A (e i) i‖ := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> simp [h]
      rw [hsign,norm_prod]
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
        Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => norm_nonneg (A (e i) i))
          (fun i _ => hA (e i) i)
    _ = _ := by simp [nsmul_eq_mul]

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)

local notation "φ" => scatteringDeterminant Γ C E
local notation "μ" => ActualPDE.surfaceArea Γ
local notation "N" => Fintype.card (Equiv.Perm (Fin C.count))

/-- Uniform upper bound for the literal determinant in the actual
region of initial series convergence beyond two. -/
theorem exists_actual_initial_scattering_determinant_bound
    (hE : EisensteinIdentification Γ C E) :
    ∃ B≥0, ∀ s : ℂ, (2:ℝ)≤Complex.re s → ‖φ s‖≤B := by
  let K : ℝ := ∑ i : Fin C.count, ∑ j : Fin C.count, ‖scatteringMatrix Γ C E 2 i j‖
  have hK : 0≤K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  refine ⟨(N:ℝ)*K^C.count,by positivity,fun s hs => ?_⟩
  apply complex_det_bound
  intro i j
  refine (original_initial_scattering_norm_le_at_two Γ C i j E hE s hs).trans ?_
  exact (Finset.single_le_sum (fun k _ => norm_nonneg (scatteringMatrix Γ C E 2 i k)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg (scatteringMatrix Γ C E 2 k l))
      (Finset.mem_univ i))

/-- The fixed-distance estimate for the literal determinant away from
the real portion of the middle strip. -/
theorem exists_actual_middle_scattering_determinant_bound
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hArea : μ univ≠⊤) (hE : EisensteinIdentification Γ C E) :
    ∃ B≥0, ∀ s : ℂ, (1/2:ℝ)<Complex.re s → Complex.re s≤2 → 1 ≤ |s.im| →
      ‖φ s‖ ≤ B*(1+‖s‖)^(3*C.count)/(s.re-1/2)^C.count := by
  classical
  choose D hD hB using original_scattering_middle_strip_growth Γ C hG hArea E hE
  let K : ℝ := ∑ i, ∑ j, D i j
  have hK : 0≤K := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hD i j
  have hBound (i j : Fin C.count) : D i j ≤ K :=
    (Finset.single_le_sum (fun k _ => hD i k) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun l _ => hD k l) (Finset.mem_univ i))
  refine ⟨(N:ℝ)*K^C.count,by positivity,fun s hs hs' hi => ?_⟩
  let d := Complex.re s-1/2
  let q := 1+‖s‖
  have hd : 0≤d := (sub_nonneg.mpr hs.le)
  have hq : 0≤q^3 := by unfold q; positivity
  have hMat (i j : Fin C.count) : ‖scatteringMatrix Γ C E s i j‖ ≤ K*q^3/d :=
    (hB i j s hs hs' hi).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hBound i j) hq) hd)
  calc
    _ ≤ (N:ℝ)*(K*q^3/d)^C.count := complex_det_bound _ _ hMat
    _ = _ := by rw [div_pow,mul_pow,←pow_mul,←mul_div_assoc,mul_assoc]

/-- Uniform positive-real-axis control and the global distance growth
hold for the holomorphic pole correction built from the actual series. -/
theorem actual_pole_correction_growth
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hArea : μ univ≠⊤) (hE : EisensteinIdentification Γ C E)
    {M : ℕ} (p : Fin M→ℝ) (hp : ∀ j, (1/2:ℝ)<p j)
    (F : ℂ→ℂ) (hF : ∀ z : ℂ, (1/2:ℝ)≤Complex.re z → AnalyticAt ℂ F z)
    (hAgree : ∀ z : ℂ, (1/2:ℝ)≤Complex.re z → AnalyticAt ℂ φ z →
      F =ᶠ[𝓝 z] (fun w => realPoleProduct p w*φ w)) :
    ∃ B≥0,
      (∀ z : ℂ, (0:ℝ)<Complex.re z →
        ‖F (z+1/2)‖≤B*(1+‖z‖)^(3*C.count)/(Complex.re z)^C.count) ∧
      IsBoundedUnder (·≤·) atTop (fun x : ℝ => ‖F ((x:ℂ)+1/2)‖) := by
  obtain ⟨I,hI,hInitial⟩ := exists_actual_initial_scattering_determinant_bound Γ C E hE
  obtain ⟨D,hD,hMiddle⟩ := exists_actual_middle_scattering_determinant_bound Γ C E hG hArea hE
  have hBind (s : ℂ) (hs : (1/2:ℝ)<Complex.re s) (hr : s.im≠0 ∨ 1<Complex.re s) :
      ‖F s‖≤‖φ s‖ := by
    have ha := original_scattering_determinant_analyticAt_of_regular_right Γ C hG hArea E hE s hs hr
    rw [(hAgree s hs.le ha).eq_of_nhds,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (realPoleProduct_norm_le_one p hp hs.le)
  exact pole_corrected_growth_of_strip_bounds φ F C.count I D hI hD hF hInitial hMiddle hBind

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
