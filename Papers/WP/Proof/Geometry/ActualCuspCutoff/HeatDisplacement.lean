import Papers.WP.Proof.Geometry.HyperbolicMetric
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The uniform displacement step of Appendix N.3: use the single
upstairs probability law, its equivariance, and the actual quotient
projection. No quotient-specific heat tail is required. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Set Metric MeasureTheory Filter
open scoped ENNReal UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.PlanarCutoffs
open WP.Geometry.HyperbolicModel

/-- The single fixed-time hyperbolic heat kernel gives the same small
displacement tail on all the actual quotients. The ordinary heat
equivariance is supplied for the SAME law on the upper half-plane. -/
theorem uniform_quotient_heat_displacement (κ : ℍ → Measure ℍ)
    (hProb : IsProbabilityMeasure (κ UpperHalfPlane.I))
    (hIso : ∀ (A : SL(2,ℝ)) (p : ℍ), κ (A • p) = Measure.map (fun z => A • z) (κ p))
    (α : ℝ) (hα : 0 < α) :
    ∃ R : ℝ, 0 < R ∧ ∀ (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] (p : ℍ),
      (Measure.map (OrbitSurface.projection Γ) (κ p)) (ball (OrbitSurface.projection Γ p) R)ᶜ <
        ENNReal.ofReal α := by
  let := hProb
  let C (n : ℕ) := (ball UpperHalfPlane.I ((n:ℝ)+1))ᶜ
  have hC : ∀ n, MeasurableSet (C n) := fun _ => isOpen_ball.measurableSet.compl
  have hAnti : Antitone C := fun a b hab => compl_subset_compl.mpr
    (ball_subset_ball (by exact_mod_cast (Nat.succ_le_succ hab)))
  have hInter : ⋂ n, C n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨N,hN⟩ := exists_nat_gt (dist z UpperHalfPlane.I)
    exact (mem_iInter.mp hz N) (mem_ball.mpr (hN.trans (lt_add_one _)))
  have hlim := tendsto_measure_iInter_atTop (μ:=κ UpperHalfPlane.I)
    (fun n => (hC n).nullMeasurableSet) hAnti ⟨0,measure_ne_top _ _⟩
  rw [hInter,measure_empty] at hlim
  obtain ⟨N,hN⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hα))).exists
  let R := (N:ℝ)+1
  refine ⟨R,by positivity,?_⟩
  intro Γ hΓ p
  obtain ⟨A,hA⟩ := MulAction.exists_smul_eq SL(2,ℝ) UpperHalfPlane.I p
  have hSame : κ p (ball p R)ᶜ = κ UpperHalfPlane.I (C N) := by
    rw [←hA,hIso,Measure.map_apply (isometry_smul ℍ A).continuous.measurable
      isOpen_ball.measurableSet.compl]
    congr 1
    ext z
    simp only [mem_preimage,mem_compl_iff,mem_ball,(isometry_smul ℍ A).dist_eq,C,R]
  rw [Measure.map_apply (OrbitSurface.measurable_projection Γ) isOpen_ball.measurableSet.compl]
  apply lt_of_le_of_lt (measure_mono ?_) (hSame.trans_lt hN)
  intro z hz hBall
  exact hz ((OrbitSurface.dist_projection_le Γ z p).trans_lt hBall)

end WP.V5.Spectral.PlanarCutoffs
