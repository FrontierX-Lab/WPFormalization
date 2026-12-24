import Papers.WP.Proof.Spectral.EisensteinPhase.ResolventGraphGrowth
import Papers.WP.Proof.Spectral.EisensteinPhase.ScatteringResolventReadout
import Papers.WP.Proof.Spectral.EisensteinPhase.CompactForceGrowth
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.GraphHorocycleAverage
import Papers.WP.Proof.Spectral.EisensteinConstantTerm.HeightOneCutoffVanishing

/-! The original height-one scattering matrix satisfies the polynomial
resolvent estimate in the middle strip, away from the real axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set Filter MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Stage1.RegularizedHeat.EisensteinConstantTerm
open ActualOperator PartialSpectral

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (C : Cusps.CuspAtlas Γ)

local notation "Q" => ActualPDE.Surface Γ
local notation "μ" => ActualPDE.surfaceArea Γ

theorem original_scattering_middle_strip_growth
    (hG : GraphSingleValued (closedDifferentialGraph Γ)) (hArea : μ univ≠⊤)
    (E : Fin C.count → ℂ → Q → ℂ) (hE : EisensteinIdentification Γ C E)
    (i j : Fin C.count) :
    ∃ B ≥ 0, ∀ s : ℂ, (1/2:ℝ)<Complex.re s → Complex.re s≤2 → 1 ≤ |s.im| →
      ‖scatteringMatrix Γ C E s i j‖ ≤ B*(1+‖s‖)^3/(s.re-1/2) := by
  classical
  let A := laplacian Γ hG
  obtain ⟨T,hT,hCut⟩ := exists_native_cutoff_zero_on_height_one_periods Γ C hE
  obtain ⟨F,_,hF⟩ := exists_entire_actual_cusp_force Γ C j hArea (hT j)
  obtain ⟨K,hK,hGrowth⟩ := original_compact_cusp_force_strip_growth Γ C j hArea (hT j) F hF
  let y : {y : ℝ // 0<y} := ⟨1,by norm_num⟩
  obtain ⟨L,hL⟩ := exists_actual_graph_horocycle_average Γ hG hArea (C.scaling i) y
  refine ⟨3*‖L‖*K+2,by positivity,fun s hs hs' hIm => ?_⟩
  have hIm' : s.im ≠ 0 := by
    intro h
    norm_num [h] at hIm
  let z : ℂ := s * (1 - s)
  let W := -(partialResolvent A z (F s))
  have hRes : IsResolventAt A z := actual_eisenstein_eigenvalue_resolvent Γ hG s hs hIm'
  let x : A.graph := ⟨(W, z • W - F s), negative_resolvent_pair_mem_graph A z hRes (F s)⟩
  have hNorm : ‖x‖ ≤ 3 * K * (1 + ‖s‖) ^ 3 / (s.re - 1 / 2) :=
    negative_resolvent_pair_strip_bound A (laplacian_selfAdjoint Γ hG) s hs hs' hIm hRes
      (F s) K hK (hGrowth s hs.le hs')
  rw [original_scattering_eq_resolvent_graph_readout Γ C hG hArea E hE i j s hs (Or.inl hIm')
    (hT j) (hCut i j s) (F s) (hF s) hRes L hL x rfl]
  obtain ⟨hd, hd2, hq, _, _⟩ := middle_strip_parameter_bounds s hs hs' hIm
  apply middle_strip_readout_bound K (1 + ‖s‖) (s.re - 1 / 2) ‖L‖ _ hq hd hd2
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_left hNorm (norm_nonneg _))
  · split <;> simp

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
