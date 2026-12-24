import Papers.WP.Proof.Geometry.ActualCarrierWall.Lines

noncomputable section
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.CarrierWall
open Set Metric WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open FiniteCut ConvexDomain PrimitiveAxisBridge

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ)) (z : ℍ)
  (C : Set ℍ) (hC : GeodesicallyConvex C)
  (o : ℍ) (ho : o ∈ interior C) (i : BoundaryWall C)
  (hPC : pathComponentIn (upstairsCut Γ F) z ⊆ C)

include hC o ho hPC

omit [DiscreteTopology Γ] in
/-- A boundary wall hit by this actual component is itself an actual lift
line, with its WHOLE line in the component. This is a proved incidence. -/
theorem wall_is_lift_line (x : ℍ) (hx : x ∈ pathComponentIn (upstairsCut Γ F) z)
    (hxi : x ∈ i.val) : i.val ∈ liftLines Γ F ∧
      i.val ⊆ pathComponentIn (upstairsCut Γ F) z := by
  have hxcut := hx.target_mem
  rw [upstairsCut_eq_union] at hxcut
  obtain ⟨L, hL, hxL⟩ := mem_iUnion₂.mp hxcut
  have he := line_eq_wall_of_point Γ F z C hC o ho i hPC x hx hxi L hL hxL
  exact ⟨he ▸ hL, he ▸ line_subset_pathComponent Γ F z x hx L hL hxL⟩

/-- Genuine local finiteness of arbitrary primitive lift lines isolates the
wall at a carrier boundary point. Simplicity/disjointness is not assumed. -/
theorem wall_neighborhood (x : ℍ) (hx : x ∈ pathComponentIn (upstairsCut Γ F) z)
    (hxi : x ∈ i.val) :
    ∃ r > 0, ball x r ∩ upstairsCut Γ F = ball x r ∩ i.val := by
  have hclosed (L : liftLines Γ F) : IsClosed (L : Set ℍ) := by
    obtain ⟨c, _, γ, he⟩ := L.property
    rw [he]
    exact axisLift_closed Γ c γ
  have hn := (liftLines_locallyFinite Γ F).iInter_compl_mem_nhds hclosed x
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hiPC := (wall_is_lift_line Γ F z C hC o ho i hPC x hx hxi).2
  refine ⟨r, hr, ?_⟩
  ext y
  constructor
  · rintro ⟨hyB, hyK⟩
    rw [upstairsCut_eq_union] at hyK
    obtain ⟨L, hL, hyL⟩ := mem_iUnion₂.mp hyK
    by_cases hLi : L = i.val
    · exact ⟨hyB, hLi ▸ hyL⟩
    · have hxL : x ∉ L := fun h => hLi
        (line_eq_wall_of_point Γ F z C hC o ho i hPC x hx hxi L hL h)
      have hnL := mem_iInter₂.mp (hball hyB) (⟨L, hL⟩ : liftLines Γ F) hxL
      exact (hnL hyL).elim
  · rintro ⟨hyB, hyi⟩
    exact ⟨hyB, (hiPC hyi).target_mem⟩

end WP.V5.Stage1.CarrierWall
