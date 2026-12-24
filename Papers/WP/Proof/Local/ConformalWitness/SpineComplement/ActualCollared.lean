import Papers.WP.Proof.Local.ConformalWitness.SpineComplement.ActualComplement
import Papers.WP.Proof.Local.ConformalWitness.Neighborhoods.NativeLift
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.AlternatingWitness
import Papers.WP.Proof.Geometry.CoherentSL.Lift
import Papers.WP.Proof.Geometry.ActualStrongTraceCollars.Collars
import Papers.WP.Proof.External.GeodesicCollaredRegularNeighborhood
import Mathlib.Topology.Connected.TotallyDisconnected

/-! Preserve ONE genuine strong ordinary neighborhood, then prove its whole
spine-complement and its actual finite boundary-cycle count from the actual
alternating geometry. Never upgrade an arbitrary weak collar-less witness. -/

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.SpineComplement

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.Neighborhoods
open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1 WP.V5.Stage1.NeighborhoodTransport WP.V5.Stage1.GeodesicNeighborhood

/-- The actual collar plus proved whole complement connectivity force exactly
ONE cycle of THIS D's original rotation. No rotation calibration is assumed. -/
theorem boundary_cycle_card_one {X : Type} [MetricSpace X]
    (N : EmbeddedNetwork.{0,0} X) (D : NeighborhoodData N)
    (hC : StrongTrace.SpineCollars D)
    (hConn : IsPathConnected {p : D.region | p.val ∉ N.support}) :
    Nat.card (D.rotation.BoundaryCycle N) = 1 := by
  obtain ⟨E, _⟩ := hC
  let := isPathConnected_iff_pathConnectedSpace.mp hConn
  let f : {p : D.region | p.val ∉ N.support} → D.rotation.BoundaryCycle N :=
    fun p => boundaryWalkCycle N D.rotation (E.symm p).1
  have hf : Continuous f :=
    (boundaryWalkCycle N D.rotation).continuous.comp
      (continuous_fst.comp E.symm.continuous)
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨q, hq⟩ := boundaryWalkCycle_surjective N D.rotation c
    refine ⟨E (q, ⟨0, by simp⟩), ?_⟩
    change boundaryWalkCycle N D.rotation (E.symm (E (q, ⟨0, by simp⟩))).1 = c
    rw [E.symm_apply_apply]
    exact hq
  have hc : IsPreconnected (univ : Set (D.rotation.BoundaryCycle N)) := by
    rw [← hsurj.range_eq]
    simpa only [image_univ] using isPreconnected_univ.image f hf.continuousOn
  let : Subsingleton (D.rotation.BoundaryCycle N) :=
    ⟨fun c d => hc.subsingleton (mem_univ c) (mem_univ d)⟩
  let : Nonempty (D.rotation.BoundaryCycle N) :=
    ⟨f (Classical.choice (inferInstance : Nonempty {p : D.region | p.val ∉ N.support}))⟩
  exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩

/-- Consume only the two previously approved ordinary classical roots, on the
actual coherent free/discrete SL range, and retain the SAME D with its full
collar and containment. The actual OWN one-face theorem supplies connectivity
and hence the actual one-cycle conclusion on the unchanged PSL quotient. -/
theorem collared_neighborhood_of_chords (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group) (c : Fin 2 → ℝ → ℍ) (ell : Fin 2 → ℝ)
    (hc : ∀ i, Isometry (c i)) (hstart : ∀ i, c i 0 = UpperHalfPlane.I)
    (hend : ∀ i, c i (ell i) = a i • UpperHalfPlane.I) (hpos : ∀ i, 0 < ell i)
    (hR : ∀ i, c i '' Icc 0 (ell i) = range (segment (a i)))
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) (hAlt : alternatingRays a) :
    letI := nativeMetric Gamma
    let N := networkOfChords Gamma a ha c ell hc hstart hend hpos hR hf hcross
    ∀ U : Set (OrbitSurface Gamma), IsOpen U → N.support ⊆ U →
      ∃ D : NeighborhoodData N, D.region ⊆ U ∧ StrongTrace.SpineCollars D ∧
        IsPathConnected {p : D.region | p.val ∉ N.support} ∧
        Nat.card (D.rotation.BoundaryCycle N) = 1 := by
  let := nativeMetric Gamma
  let N := networkOfChords Gamma a ha c ell hc hstart hend hpos hR hf hcross
  let l : SL2Lift (Deck Gamma) := CoherentLift.classicalLift (Deck Gamma) Gamma.property.2
  let : DiscreteTopology l.group := CoherentLift.lift_discrete (Deck Gamma) l
  let : IsCancelSMul l.group ℍ :=
    CoherentLift.classicalLift_free (Deck Gamma) Gamma.property.2
  let e := nativeLiftIsometry Gamma l
  let M := mapNetwork e.symm N
  have hM : ProjectedGeodesicEdges l.group M := by
    intro i
    refine ⟨c i, hc i, ?_⟩
    intro t
    change e.symm (projection Gamma (c i t)) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (c i t)
    exact nativeLift_symm_projection Gamma l (c i t)
  change ∀ U : Set (OrbitSurface Gamma), IsOpen U → N.support ⊆ U →
    ∃ D : NeighborhoodData N, D.region ⊆ U ∧ StrongTrace.SpineCollars D ∧
      IsPathConnected {p : D.region | p.val ∉ N.support} ∧
      Nat.card (D.rotation.BoundaryCycle N) = 1
  intro U hU hNU
  have hMU : M.support ⊆ e ⁻¹' U := by
    rw [mapNetwork_support]
    rintro _ ⟨p, hp, rfl⟩
    change e (e.symm p) ∈ U
    rw [e.apply_symm_apply]
    exact hNU hp
  obtain ⟨D, hDU, hC⟩ := SupportRelativeClassical.collared_small_regular_neighborhood
    l.group M hM (e ⁻¹' U) (hU.preimage e.continuous) hMU
  have hout : ∃ D' : NeighborhoodData (mapNetwork e M),
      D'.region ⊆ U ∧ StrongTrace.SpineCollars D' := by
    refine ⟨mapNeighborhood e M D, ?_, StrongTrace.map_spineCollars e M D hC⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hDU hp
  have hback : ∃ D' : NeighborhoodData N, D'.region ⊆ U ∧ StrongTrace.SpineCollars D' :=
    (mapNetwork_inverse e.symm N) ▸ hout
  obtain ⟨D', hD'U, hD'C⟩ := hback
  have hN := networkOfChords_support Gamma a ha c ell hc hstart hend hpos hR hf hcross
  have hConn := actual_spine_complement_pathConnected Gamma a ha hf hcross hAlt N hN D'
  exact ⟨D', hD'U, hD'C, hConn, boundary_cycle_card_one N D' hD'C hConn⟩

/-- One consumption of the original Borel geometric screen yields the exact
labelled graph, all true fibers, and arbitrarily small SAME-D strong collars
with one actual boundary cycle. No finite-area/C3/desired genus premise. -/
theorem exists_alternating_one_boundary_neighborhood (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) :
    letI := nativeMetric Gamma
    ∃ a : Fin 2 → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧ alternatingRays a ∧
      (∀ i, parameterFibers Gamma selfAllowed (a i) (a i)) ∧
      parameterFibers Gamma crossAllowed (a 0) (a 1) ∧
      ∃ N : EmbeddedNetwork.{0,0} (OrbitSurface Gamma), ∃ labels : Fin 2 ≃ N.Edge,
        N.vertices = {root Gamma} ∧ Nat.card N.Edge = 2 ∧
        (∀ i, N.start (labels i) = 0 ∧
          N.finish (labels i) = dist UpperHalfPlane.I (a i • UpperHalfPlane.I) ∧
          N.finish (labels i) ≤ (n : ℝ) ∧
          N.curve (labels i) '' Icc 0 (N.finish (labels i)) =
            range (projectedSegment Gamma (a i))) ∧
        N.support = ⋃ i : Fin 2, range (projectedSegment Gamma (a i)) ∧
        N.support ⊆ Metric.closedBall (root Gamma) (n : ℝ) ∧
        ∀ U : Set (OrbitSurface Gamma), IsOpen U → N.support ⊆ U →
          ∃ D : NeighborhoodData N, D.region ⊆ U ∧ StrongTrace.SpineCollars D ∧
            IsPathConnected {p : D.region | p.val ∉ N.support} ∧
            Nat.card (D.rotation.BoundaryCycle N) = 1 := by
  classical
  let := nativeMetric Gamma
  obtain ⟨a, ⟨ha, hs0, hs1, hf0, hf1, hcross⟩, hAlt⟩ := h
  have hs (i : Fin 2) : rootScreen n (a i) := by fin_cases i <;> assumption
  have hf (i : Fin 2) : parameterFibers Gamma selfAllowed (a i) (a i) := by
    fin_cases i <;> assumption
  have hC (i : Fin 2) := exists_unit_chord (selfFibers_mover Gamma (hf i))
  choose c ell hc hstart hend hpos hlen hR using hC
  let N := networkOfChords Gamma a ha c ell hc hstart hend hpos hR hf hcross
  have hSupport := networkOfChords_support Gamma a ha c ell hc hstart hend hpos hR hf hcross
  refine ⟨a, ha, hAlt, hf, hcross, N, Equiv.refl (Fin 2), rfl,
    by simp [N, networkOfChords], ?_, hSupport, ?_, ?_⟩
  · intro i
    refine ⟨rfl, hlen i, ?_, ?_⟩
    · change ell i ≤ (n : ℝ)
      rw [hlen i]
      simpa only [segment_one, dist_comm] using hs i 1
    · change (fun t => projection Gamma (c i t)) '' Icc 0 (ell i) = _
      calc
        (fun t => projection Gamma (c i t)) '' Icc 0 (ell i) =
            projection Gamma '' (c i '' Icc 0 (ell i)) := by rw [Set.image_image]
        _ = projection Gamma '' range (segment (a i)) := by rw [hR i]
        _ = range (projectedSegment Gamma (a i)) := (Set.range_comp _ _).symm
  · rw [hSupport]
    intro z hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
    change orbitDistance Gamma (segment (a i) t) UpperHalfPlane.I ≤ (n : ℝ)
    exact (orbit_le_dist Gamma _ _).trans (hs i t)
  · exact collared_neighborhood_of_chords Gamma a ha c ell hc hstart hend hpos hR hf hcross hAlt

end WP.V5.Local.ConformalWitness.SpineComplement
