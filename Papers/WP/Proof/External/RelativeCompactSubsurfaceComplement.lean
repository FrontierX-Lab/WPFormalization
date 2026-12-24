import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualRelativeExteriorTheorem
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualWeakExteriorTheorem

/-! ONE stronger ordinary Stage1 input at the EXACT adopted conjunction:
old compact-subset target AND actual relative exterior closures. Disk caps
are essentialized before graph-of-groups normal forms; actual closed end
parametrizations/physical attachment are deferred ordinary representation.
No graph, ambient supporting piece, filling, budget or statistic occurs. -/
noncomputable section
namespace WP.V5.Stage1.SupportRelativeClassical
open WP.V5.Stage1.SupportRelativeCandidate

/-- Independently reviewed ordinary compact-pi1-surjective-subsurface
classification, retaining the complete old target and the actual relative
closure/attachment/physical-end trichotomy, without whole graph assembly. -/
theorem compact_subsurface_relative_exterior :
    StrengthenedCompactSubsurfaceTarget :=
  ⟨actual_weak_compact_subsurface_of_relative actual_compact_subsurface_relative_exterior,
    actual_compact_subsurface_relative_exterior⟩

end WP.V5.Stage1.SupportRelativeClassical
