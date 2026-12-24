import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.FirstHit
import Papers.WP.Proof.Local.ConformalWitness.OpenOneFace.ActualOneFace
import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.RoseNetwork
import Papers.WP.Proof.Geometry.ActualRNRegion.Paths

/-! Apply the actual small connected complement and the SAME given regular
neighborhood's own deformation. No compatibility at infinity of a collar is
assumed, and no regular-neighborhood rotation is silently recalibrated. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.SpineComplement

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.EdgeCharts WP.V5.Local.ConformalWitness.OpenOneFace
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry

/-- Every actual regular neighborhood of this SAME alternating graph has a
path-connected entire complement of its spine, including its physical boundary.
The deformation and the open thin neighborhood provide the paths internally. -/
theorem actual_spine_complement_pathConnected (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    ∀ (N : EmbeddedNetwork.{0,0} (OrbitSurface Gamma))
      (_hN : N.support = ⋃ i : Fin 2, range (projectedSegment Gamma (a i)))
      (D : NeighborhoodData N), IsPathConnected {p : D.region | p.val ∉ N.support} := by
  let := nativeMetric Gamma
  intro N hN D
  have hGclosed : IsClosed N.support := by
    rw [hN]
    exact (support_isCompact Gamma a).isClosed
  have hNU : (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ⊆ interior D.region := by
    rw [← hN]
    exact D.support_interior
  obtain ⟨V, hV, hGV, hVU, hConn⟩ :=
    exists_actual_open_one_face Gamma a ha hf hcross hAlt
      (interior D.region) isOpen_interior hNU
  rw [← hN] at hGV hConn
  let G : Set D.region := Subtype.val ⁻¹' N.support
  let W : Set D.region := Subtype.val ⁻¹' V
  have hG : IsClosed G := hGclosed.preimage continuous_subtype_val
  have hW : IsOpen W := hV.preimage continuous_subtype_val
  have hGW : G ⊆ W := fun _ hp => hGV hp
  have hCW : IsPathConnected (W \ G) :=
    hConn.preimage_coe (fun _ hp => interior_subset (hVU hp.1))
  have hReach : ∀ p ∉ G, ∃ q ∈ G, Nonempty (Path p q) := by
    intro p _
    let q := WP.V5.Stage1.ActiveChambers.neighborhoodInclusion N D (D.retract p)
    refine ⟨q, ?_, ⟨WP.V5.Stage1.RNRegion.pathToGraph N D p⟩⟩
    exact (D.retract p).property
  exact complement_pathConnected_of_paths G hG hReach W hW hGW hCW

end WP.V5.Local.ConformalWitness.SpineComplement
