import Papers.WP.Proof.Critical.ShortConfigurationRecordingDiskAvoidance

/-! OWN plane-component exclusion. The homotopy is genuinely in the
specified actual region; no disk/filling conclusion is a source field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
universe u
namespace WP.V5.Stage1.CarrierFillingRegions
open Set WP.External.ShortLoopStraighteningGeometry
open WP.Critical.ShortConfiguration

/-- A loop contained in a region homeomorphic to C contracts INSIDE that
region, hence is freely nullhomotopic in the original ambient space. -/
lemma plane_loop_nullhomotopic {X:Type u} [MetricSpace X] (U:Set X)
    (e:U≃ₜℂ) (f:WP.External.ShortLoopStraighteningGeometry.ClosedLoop X)
    (hsub:f.trace⊆U) :
    ∃x,f.FreelyHomotopic (ClosedLoop.constant x) := by
  let q:WP.External.ShortLoopStraighteningGeometry.ClosedLoop U:={
    map:=⟨fun t=>⟨f.map t,hsub ⟨t,rfl⟩⟩,f.map.continuous.subtype_mk _⟩
    closed:=Subtype.ext f.closed }
  let :ContractibleSpace U:=e.contractibleSpace
  obtain ⟨x,hx⟩:=ClosedLoop.contractible_nullhomotopic q
  let inc:C(U,X):=⟨Subtype.val,continuous_subtype_val⟩
  have hp:=ClosedLoop.homotopy_postcompose hx inc
  have hq:ClosedLoop.postcompose q inc=f := by
    apply ClosedLoop.ext_map
    rfl
  rw [hq] at hp
  exact ⟨x.val,by simpa [ClosedLoop.postcompose,ClosedLoop.constant,inc] using hp⟩

lemma positive_loop_not_contained_plane {X:Type u} [MetricSpace X]
    (f:WP.External.ShortLoopStraighteningGeometry.ClosedLoop X)
    (hpos:f.PositiveHomotopyLength) (U:Set X) (e:U≃ₜℂ) : ¬f.trace⊆U := by
  intro hsub
  exact ClosedLoop.not_positive_of_nullhomotopic f (plane_loop_nullhomotopic U e f hsub) hpos

end WP.V5.Stage1.CarrierFillingRegions
