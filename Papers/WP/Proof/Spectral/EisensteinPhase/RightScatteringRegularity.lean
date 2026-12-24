import Papers.WP.Proof.Spectral.EisensteinPhase.ResolventGraphGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.ScatteringResolventReadout
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.GraphHorocycleAverage
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing
import Papers.WP.Proof.Spectral.ResidueRank.Actual

/-! Direct holomorphy of the original height-one scattering readout at
the nonreal right parameters and throughout the initial half-plane. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal Topology

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "V" => ActualOperator.H Γ
local notation "μ" => ActualPDE.surfaceArea Γ

/-- The analytic graph resolvent computes the literal height-one matrix
in the regular right half-plane. -/
theorem original_scattering_matrix_analyticAt_of_regular_right
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) (s₀ : ℂ) (hs₀ : (1/2:ℝ)<Complex.re s₀)
    (hr₀ : s₀.im≠0 ∨ 1<Complex.re s₀) :
    AnalyticAt ℂ (fun s => scatteringMatrix Γ C E s i j) s₀ := by
  classical
  let A := laplacian Γ hG
  obtain ⟨T,hT,hCut⟩ := exists_native_cutoff_zero_on_height_one_periods Γ C hE
  obtain ⟨F,hFA,hF⟩ := exists_entire_actual_cusp_force Γ C j hArea (hT j)
  let y : {y : ℝ // 0<y} := ⟨1,by norm_num⟩
  obtain ⟨L,hL⟩ := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y
  obtain ⟨ℓ,hℓ,_⟩ := exists_extension_norm_eq A.graph L
  let z (s : ℂ) := s*(1-s)
  let W (s : ℂ) := -(partialResolvent A (z s) (F s))
  let X (s : ℂ) : V × V := (W s,z s • W s-F s)
  let M (s : ℂ) := ℓ (X s) - (if i=j then 1 else 0)
  have hRes (s : ℂ) (hs : (1/2:ℝ)<Complex.re s) (hr : s.im≠0 ∨ 1<Complex.re s) :
      IsResolventAt A (z s) := by
    rcases hr with h|h
    · exact actual_eisenstein_eigenvalue_resolvent Γ hG s hs h
    · exact initial_eisenstein_parameter_resolvent Γ hG s h
  have hMA : AnalyticAt ℂ M s₀ := by
    have hW : AnalyticAt ℂ W s₀ :=
      actual_resolvent_remainder_analyticAt Γ hG F s₀ (hFA s₀) (hRes s₀ hs₀ hr₀)
    have hZ : AnalyticAt ℂ z s₀ := analyticAt_id.mul (analyticAt_const.sub analyticAt_id)
    have hX : AnalyticAt ℂ X s₀ := hW.prod ((hZ.smul hW).sub (hFA s₀))
    exact ((ℓ.analyticAt (X s₀)).comp (f := X) hX).sub analyticAt_const
  apply hMA.congr
  have hRight : ∀ᶠ s : ℂ in 𝓝 s₀, (1/2:ℝ)<Complex.re s :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs₀
  have hReg : ∀ᶠ s : ℂ in 𝓝 s₀, s.im≠0 ∨ 1<Complex.re s := by
    have hU : IsOpen ({s : ℂ | s.im≠0} ∪ {s : ℂ | (1:ℝ)<Complex.re s}) :=
      (isOpen_ne_fun Complex.continuous_im continuous_const).union
        (isOpen_lt continuous_const Complex.continuous_re)
    exact hU.mem_nhds hr₀
  filter_upwards [hRight,hReg] with s hs hr
  have hS := hRes s hs hr
  let x : A.graph := ⟨X s, negative_resolvent_pair_mem_graph A (z s) hS (F s)⟩
  change ℓ (X s) - _ = _
  rw [show ℓ (X s) = L x from hℓ x]
  exact (original_scattering_eq_resolvent_graph_readout Γ C hG hArea E hE i j s hs hr
    (hT j) (hCut i j s) (F s) (hF s) hS L hL x rfl).symm

theorem original_scattering_determinant_analyticAt_of_regular_right
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (s : ℂ) (hs : (1/2:ℝ)<Complex.re s) (hr : s.im≠0 ∨ 1<Complex.re s) :
    AnalyticAt ℂ (scatteringDeterminant Γ C E) s :=
  WP.V5.Stage1.ResidueRank.determinant_analyticAt _ _ fun i j =>
    original_scattering_matrix_analyticAt_of_regular_right Γ C hG hArea E hE i j s hs hr

#print axioms original_scattering_matrix_analyticAt_of_regular_right
#print axioms original_scattering_determinant_analyticAt_of_regular_right

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
