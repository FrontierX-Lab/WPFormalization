import Papers.WP.Proof.Geometry.ActualFiniteCutLocalBoundary
import Papers.WP.Proof.Local.ClusterHulls.LineFamilies

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups Classical Topology
namespace WP.V5.Local.HullComponents
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.ClusterHulls

/-- Actual whole lift lines lying in ONE actual CONNECTED graph component.
The finite catalogue is arbitrary; simplicity/disjointness are not required. -/
def nativeComponentLines (Delta : Subgroup SL(2,ℝ)) (F : Finset (Classes.Primitive Delta))
    (p : ℍ) : LineFamily :=
  {L | L ∈ liftLines Delta F ∧ L ⊆ connectedComponentIn (upstairsCut Delta F) p}

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]
  (F : Finset (Classes.Primitive Delta)) (p : ℍ)

omit [DiscreteTopology Delta] in
lemma nativeComponentLine_isLine (L : nativeComponentLines Delta F p) : IsLine L.val := by
  obtain ⟨c,_hc,g,he⟩ := L.property.1
  exact ⟨conjugateAxis (liftFrame Delta c g),isometry_conjugateAxis _,
    (axisLift_eq_normalized Delta c g).symm.trans he.symm⟩

omit [DiscreteTopology Delta] [IsCancelSMul Delta ℍ] in
lemma nativeComponentLine_closed (L : nativeComponentLines Delta F p) : IsClosed L.val := by
  obtain ⟨c,_hc,g,he⟩ := L.property.1
  rw [he]
  exact axisLift_closed Delta c g

omit [DiscreteTopology Delta] [IsCancelSMul Delta ℍ] in
lemma nativeComponentLine_nonempty (L : nativeComponentLines Delta F p) : L.val.Nonempty := by
  obtain ⟨c,_hc,g,he⟩ := L.property.1
  rw [he]
  exact ⟨g • (Classes.representative Delta c).axis 0,(mem_axisLift Delta c g _).mpr ⟨0,rfl⟩⟩

lemma nativeComponentLines_locallyFinite :
    LocallyFinite (fun L : nativeComponentLines Delta F p => L.val) := by
  let i : nativeComponentLines Delta F p → liftLines Delta F := fun L => ⟨L.val,L.property.1⟩
  have hi : Function.Injective i := by
    intro L K he
    exact Subtype.ext (congrArg (fun M : liftLines Delta F => M.val) he)
  exact (liftLines_locallyFinite Delta F).comp_injective hi

omit [DiscreteTopology Delta] [IsCancelSMul Delta ℍ] in
/-- This real family covers the WHOLE actual connected component. Each full
line through a component point stays in that component by preconnectedness;
no path/connected component identification is assumed. -/
theorem nativeComponentLines_union : lineUnion (nativeComponentLines Delta F p)=
    connectedComponentIn (upstairsCut Delta F) p := by
  apply Subset.antisymm
  · rintro x hx
    obtain ⟨L,hL,hxL⟩ := mem_iUnion₂.mp hx
    exact hL.2 hxL
  · intro x hx
    have hxCut := connectedComponentIn_subset (upstairsCut Delta F) p hx
    obtain ⟨L,hLF,hxL⟩ := mem_iUnion₂.mp ((upstairsCut_eq_union Delta F).subset hxCut)
    have hLC : IsPreconnected L := by
      obtain ⟨c,_hc,g,he⟩ := hLF
      rw [he,axisLift,←range_comp]
      exact isPreconnected_range (((isometry_smul ℍ (g : SL(2,ℝ))).comp
        (Classes.representative Delta c).isometry).continuous)
    have hLSub : L ⊆ upstairsCut Delta F := by
      intro z hz
      exact (upstairsCut_eq_union Delta F).symm.subset (mem_iUnion₂.mpr ⟨L,hLF,hz⟩)
    have hCC := hLC.subset_connectedComponentIn hxL hLSub
    rw [←connectedComponentIn_eq hx] at hCC
    exact mem_iUnion₂.mpr ⟨L,⟨hLF,hCC⟩,hxL⟩

end WP.V5.Local.HullComponents
