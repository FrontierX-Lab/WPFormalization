import Papers.WP.Proof.Geometry.ActualPositiveBuffer.CuspBuffer

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Metric
namespace WP.V5.Stage1.CylinderCompact
open WP.V5.Stage1.PositiveBuffer

/-- Every TRUE compact subset of H has a genuine positive rectangle buffer
with proved finite Euclidean H1 frontier. No boundary regularity field or
false real-axis local finiteness assumption is introduced. -/
theorem compact_positive_rectangle_buffer (K:Set ℂ) (hK:IsCompact K)
    (hpos:K⊆{w:ℂ|0<w.im}):
    ∃U:Set ℂ,IsOpen U ∧ IsCompact (closure U) ∧ closure U⊆{w:ℂ|0<w.im} ∧
      (Measure.hausdorffMeasure 1:Measure ℂ) (frontier U)≠⊤ ∧ K⊆U:=by
  obtain ⟨a,ha,halower⟩:=hK.exists_forall_le' Complex.continuous_im.continuousOn
    (show ∀w∈K,0<w.im from fun _ hw=>hpos hw)
  obtain ⟨R,hR,hKR⟩:=hK.isBounded.subset_ball_lt 0 (0:ℂ)
  let T:=closedRectangle (-R) R (a/2) (R+a+1)
  have hT:IsCompact T:=closedRectangle_compact _ _ _ _
  have hc:closure (interior T)⊆T:=closure_minimal interior_subset hT.isClosed
  refine ⟨interior T,isOpen_interior,hT.of_isClosed_subset isClosed_closure hc,?_,?_,?_⟩
  · intro w hw
    have hy:=((closedRectangle_mem _ _ _ _ w).mp (hc hw)).2.1
    exact (half_pos ha).trans_le hy
  · exact ne_top_of_le_ne_top
      (closedRectangle_frontier_hausdorff_one_finite (-R) R (a/2) (R+a+1)
        (by linarith) (by linarith)) (measure_mono frontier_interior_subset)
  · intro w hw
    have hn:‖w‖<R:=by simpa only [mem_ball,dist_zero_right] using hKR hw
    have hx:|w.re|<R:=Complex.abs_re_le_norm w |>.trans_lt hn
    have hy:w.im<R:=(le_abs_self _).trans_lt ((Complex.abs_im_le_norm w).trans_lt hn)
    apply strict_mem_interior_closedRectangle
    exact ⟨abs_lt.mp hx,⟨by linarith [halower w hw],by linarith⟩⟩

end WP.V5.Stage1.CylinderCompact
