import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.SmoothGradientCompact
import Papers.WP.Proof.Spectral.ActualLaplacian.LocalRellich.CoreEnergyPairing
import Papers.WP.Proof.Spectral.OperatorFormCore.ActualApplication
import Papers.WP.Proof.Spectral.OperatorFormCore.Classical

/-! Local Rellich for the original complete-surface closed energy, using
the genuine compact-smooth form approximation with the same surface L². -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

open Filter Set MeasureTheory InnerProductSpace
open scoped MatrixGroups UpperHalfPlane ENNReal Topology ContDiff

namespace WP.V5.Task2.CriticalMoving.ActualOperator

open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.DenseSpectral.ActualDualEnergy WP.V5.Spectral.OperatorFormCore

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private theorem compact_core_pair_quadratic_le_dual
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (p : compactCoreGraph Γ) :
    ENNReal.ofReal (inner ℂ p.val.1 p.val.2).re ≤ energy Γ hG p.val.1 := by
  have hp : p.val ∈ (laplacian Γ hG).graph := by
    rw [laplacian_graph]
    exact (compactCoreGraph Γ).le_topologicalClosure p.property
  obtain ⟨u,hu,ha⟩ := (laplacian Γ hG).mem_graph_iff.mp hp
  change (u : H Γ) = p.val.1 at hu
  change laplacian Γ hG u = p.val.2 at ha
  unfold energy
  apply le_iSup_of_le u
  rw [hu,ha]
  apply le_of_eq
  congr 1
  ring

/-- Bounded mass and actual closed energy suffice for compact restriction
on the original quotient, without a bound on the second-order graph. -/
theorem totallyBounded_quotient_restricted_actual_energy
    (hG : PartialSpectral.GraphSingleValued (closedDifferentialGraph Γ))
    (K : Set (ActualPDE.Surface Γ)) (hK : IsCompact K) (B : ℝ) (hB : 0≤B) :
    TotallyBounded (quotientL2Restrict Γ K ''
      {u : H Γ | ‖u‖ ≤ B ∧ energy Γ hG u ≤ ENNReal.ofReal (B^2)}) := by
  refine (totallyBounded_actual_restricted_smooth_gradient Γ K hK (B+1)).closure.subset ?_
  rintro _ ⟨u,⟨hu,hE⟩,rfl⟩
  obtain ⟨p,hp,_,hpE⟩ := actual_graph_approximation_of_formCoreTarget
    WP.V5.Spectral.OperatorFormCore.Classical.nonnegative_selfAdjoint_form_core Γ hG u
    (hE.trans_lt ENNReal.ofReal_lt_top)
  have hBound : ∀ᶠ n in atTop,
      ‖(p n).val.1‖ < B+1 ∧ energy Γ hG (p n).val.1 < ENNReal.ofReal ((B+1)^2) := by
    have hδ : ENNReal.ofReal (B^2) < ENNReal.ofReal ((B+1)^2) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
        (pow_lt_pow_left₀ (by linarith) hB (by norm_num))
    exact (hp.norm.eventually (Iio_mem_nhds (hu.trans_lt (by linarith)))).and
      (hpE.eventually (Iio_mem_nhds (hE.trans_lt hδ)))
  apply mem_closure_of_tendsto ((quotientL2Restrict Γ K).continuous.tendsto u |>.comp hp)
  filter_upwards [hBound] with n hn
  have hCore := (WP.V5.Stage1.CriticalTrials.compactCoreGraph_mem_iff Γ (p n).val).mp (p n).property
  obtain ⟨f,g,hf,hg,hC,hEq,hF,hG'⟩ := hCore
  obtain ⟨e,he,heC,_,heF,heE⟩ :=
    exists_compactCore_energy_density_eq_inner Γ (p n).val hf hg hC hEq hF hG'
  have hf₁ : ContDiffOn ℝ 1 (ActualPDE.zeroExtendedLift Γ f) UpperHalfPlane.upperHalfPlaneSet :=
    hf.1.of_le (by simp)
  have heEq : complexSurfaceGradientDensity Γ f hf₁ = e := by
    funext q
    obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective Γ q
    rw [complexSurfaceGradientDensity_projection,heF]
  have hQ : (inner ℂ (p n).val.1 (p n).val.2).re ≤ (B+1)^2 :=
    (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
      ((compact_core_pair_quadratic_le_dual Γ hG (p n)).trans hn.2.le)
  refine ⟨(p n).val.1,⟨f,hf,hf₁,hF,?_,?_,?_⟩,rfl⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) hn.1.le 2
  · rw [heEq]
    exact he.integrable_of_hasCompactSupport heC
  · rw [heEq,heE]
    exact hQ

#print axioms totallyBounded_quotient_restricted_actual_energy

end WP.V5.Task2.CriticalMoving.ActualOperator
