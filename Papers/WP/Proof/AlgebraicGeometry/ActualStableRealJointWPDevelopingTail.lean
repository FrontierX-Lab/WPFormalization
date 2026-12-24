import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.FilledTopology

/-! Every neighbourhood of the marked centre contains a full displacement tail. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped MatrixGroups UpperHalfPlane Topology ENNReal ContDiff Manifold
open Filter MeasureTheory Set
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
namespace Holonomy.Goldman.Periods.Filling.Developing
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open Axial Axial.Classification Axial.AxisClassification
variable {Γ Δ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
   [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk

theorem depth (r : ℝ) (hr : 0 < r) : ∃ d : ℝ, 0 < d ∧ cuspDiskRadius d < r := by
  let a := |Real.log r| + 1
  have hp : 0 < a := by unfold a; positivity
  refine ⟨Real.arsinh (Real.pi / a), Real.arsinh_pos_iff.mpr (by positivity), ?_⟩
  rw [cuspDiskRadius, Real.sinh_arsinh, neg_div, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ Real.pi_ne_zero]
  apply lt_of_lt_of_eq _ (Real.exp_log hr)
  rw [Real.exp_lt_exp]
  unfold a
  linarith [neg_le_abs (Real.log r)]

theorem centre_tail (c : ParabolicCuspClass Γ) {U : Set (FilledPoint Γ)}
    (hU : U ∈ 𝓝 (newPoint Γ c)) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ cuspClassRegionAt Γ d c, oldPoint Γ x ∈ U := by
  let o : FillDisk := ⟨0, by rw [norm_zero]; exact cuspDiskRadius_pos _⟩
  have ho : centerChart Γ c o = newPoint Γ c := by simp [o, centerChart]
  obtain ⟨ε, he, h⟩ := Metric.mem_nhds_iff.mp
    ((continuous_centerChart Γ c).continuousAt.preimage_mem_nhds (ho.symm ▸ hU))
  obtain ⟨d, hd, hsmall⟩ := depth (min ε fillRadius) (lt_min he (cuspDiskRadius_pos _))
  refine ⟨d, hd, ?_⟩
  rw [← range_classDiskMap Γ d hd c]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  have hs := lt_min_iff.mp (hz.2.trans hsmall)
  let v : PuncturedDisk fillRadius := ⟨z, hz.1, hs.2⟩
  have hv : punctureInclusion v ∈ Metric.ball o ε := by
    rw [Metric.mem_ball, Subtype.dist_eq]
    change dist z 0 < ε
    rw [dist_zero_right]
    exact hs.1
  rw [classDiskMap_depth_compatible Γ d _ hd fillCut_pos c z hz v.property,
    ← centerChart_puncture Γ c v]
  exact h hv

end Holonomy.Goldman.Periods.Filling.Developing
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical
