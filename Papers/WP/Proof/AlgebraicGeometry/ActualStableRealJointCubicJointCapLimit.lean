import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCubicJointCapGrid

/-! The coupled scales read the compact mixed coefficient from boundary samples. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Physical Physical.Weak Drop.MeasuredCut Filter MeasureTheory Set Function
open scoped _root_.Topology


theorem fifth_grid_limit :
    Tendsto (fun s => boxMoment (boundaryValue 5 2) (Embedding.refl _)
      (fun _ => 1) (![s,s ^ 2])) (𝓝[>] 0)
      (𝓝 (4 * probe (WP.dimension 5 4) (grid (boundaryValue 5 2)))) := by
  have hs (i : Fin 2) : Tendsto (fun u : ℝ => ![u,u ^ 2] i) (𝓝[>] 0) (𝓝[>] 0) := by
    fin_cases i
    · exact tendsto_id
    change Tendsto (fun s : ℝ => s ^ 2) _ _
    refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
    · simpa using ((show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from
        tendsto_id.mono_right nhdsWithin_le_nhds).pow 2)
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact pow_pos (show (0 : ℝ) < x from hx) _
  have he : axisDegrees (Embedding.refl (Fin 2)) (fun _ => 1) = fun _ => 1 :=
    funext fun i => (Embedding.refl (Fin 2)).injective.extend_apply (fun _ => 1) 0 i
  have h := geometric_box_limit 5 (Embedding.refl (Fin 2)) (fun _ => 1) hs
  rw [probe_grid (by decide) (by decide)]
  norm_num [he,Fin.sum_univ_two,WP.dimension] at h
  exact h

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic.JointCap
