import Papers.WP.Proof.Geometry.HyperbolicHausdorffTransfer.RealTransfer
import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory UpperHalfPlane
open scoped ENNReal MatrixGroups
namespace WP.V5.Stage1.HyperbolicH1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.Axial.PrimitiveRoots
open WP.Geometry.HyperbolicModel.Axial

/-- A true unit-speed full geodesic has finite hyperbolic H1 on every
compact subset. This does not presume any boundary polygon. -/
theorem isometric_line_compact_hyperbolicH1_lt_top
    (a:ℝ → ℍ) (ha:Isometry a) (K:Set ℍ) (hK:IsCompact K):
    (Measure.hausdorffMeasure 1:Measure ℍ) (range a∩K)<⊤:=by
  have hc:IsCompact (a ⁻¹' K):=ha.isClosedEmbedding.isCompact_preimage hK
  have he:a '' (a ⁻¹' K)=range a∩K:=by ext x;simp only [mem_image,mem_preimage,mem_inter_iff,mem_range];aesop
  rw [←he,ha.hausdorffMeasure_image (Or.inl (by norm_num : (0:ℝ)≤1)),hausdorffMeasure_real]
  exact hc.measure_lt_top

/-- The actual finite geodesic lift family is locally H1 finite even with
crossings, repeated endpoints and nonsimple curves. Distinct full lines
are counted by the genuine discrete-action finiteness theorem. -/
theorem actual_finite_cut_compact_hyperbolicH1_lt_top
    (Delta:Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
    (F:Finset (Classes.Primitive Delta))
    (K:Set ℍ) (hK:IsCompact K):
    (Measure.hausdorffMeasure 1:Measure ℍ) (upstairsCut Delta F∩K)<⊤:=by
  classical
  let T:Set (Set ℍ):={L|L∈liftLines Delta F ∧ (L∩K).Nonempty}
  have hT:T.Finite:=finite_lifts_meeting_compact Delta F K hK
  let _ :Fintype T:=hT.fintype
  have hu:upstairsCut Delta F∩K=⋃L:T,L.val∩K:=by
    ext x
    constructor
    · rintro ⟨hx,hxK⟩
      rw [upstairsCut_eq_union] at hx
      obtain ⟨L,hL⟩:=mem_iUnion.mp hx
      obtain ⟨hLF,hxL⟩:=mem_iUnion.mp hL
      exact mem_iUnion.mpr ⟨⟨L,hLF,⟨x,hxL,hxK⟩⟩,hxL,hxK⟩
    · intro hx
      obtain ⟨L,hxL,hxK⟩:=mem_iUnion.mp hx
      refine ⟨?_,hxK⟩
      rw [upstairsCut_eq_union]
      exact mem_iUnion.mpr ⟨L.val,mem_iUnion.mpr ⟨L.property.1,hxL⟩⟩
  have hf (L:T):(Measure.hausdorffMeasure 1:Measure ℍ) (L.val∩K)<⊤:=by
    obtain ⟨c,_hc,g,hL⟩:=L.property.1
    rw [hL,axisLift_eq_normalized]
    exact isometric_line_compact_hyperbolicH1_lt_top _ (Axial.isometry_conjugateAxis _) K hK
  rw [hu]
  exact lt_of_le_of_lt (measure_iUnion_fintype_le _ _) (ENNReal.sum_lt_top.mpr (fun L _=>hf L))

/-- Finite true hyperbolic H1 inside a compact H-region implies finite
Euclidean coordinate H1 there. No claim across the real axis is made. -/
theorem coordinateH1_compact_lt_top (S K:Set ℍ) (hK:IsCompact K)
    (hfinite:(Measure.hausdorffMeasure 1:Measure ℍ) (S∩K)<⊤):
    (Measure.hausdorffMeasure 1:Measure ℂ) (UpperHalfPlane.coe '' (S∩K))<⊤:=by
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball UpperHalfPlane.I
  rw [←coordinateH1_apply]
  exact lt_of_le_of_lt (coordinateH1_ball_le UpperHalfPlane.I r (S∩K) (inter_subset_right.trans hr))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinite)

end WP.V5.Stage1.HyperbolicH1
