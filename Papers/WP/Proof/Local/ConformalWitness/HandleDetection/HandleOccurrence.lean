import Papers.WP.Proof.Local.ConformalWitness.HandleDetection.OpenFrames
import Papers.WP.Proof.Local.ConformalWitness.ActualHandle.AlternatingHandle
import Papers.WP.Proof.Local.ConformalWitness.Handles.WindowDependence

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.HandleDetection

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.ConformalWitness.BasedLoops WP.V5.Local.ConformalWitness.ShortNetwork
open WP.V5.Local.ConformalWitness.RootedGeodesics WP.V5.Local.ConformalWitness.Neighborhoods
open WP.V5.Stage1.NeighborhoodTransport WP.Topology.StandardOrientable

/-- Literal geometric occurrence of a compact physical-frontier (1,1) piece.
This is NOT a numerical genus definition or the broader arbitrary-B,p>0
Handles.compactPositivePiece predicate. -/
def embeddedOneHandle (X : Type) [TopologicalSpace X] : Prop :=
  ∃ K : Set X, IsCompact K ∧ Nonempty (PairModel K {p | p.val ∈ frontier K} 1 1)

/-- The actual compact K, entire point homeomorphism and physical frontier
are transported through a genuine ambient isometry, not only a genus label. -/
theorem embeddedOneHandle_of_isometry {X Y : Type} [MetricSpace X] [MetricSpace Y]
    (e : X ≃ᵢ Y) (h : embeddedOneHandle X) : embeddedOneHandle Y := by
  obtain ⟨K, hK, ⟨E⟩⟩ := h
  let phi := imageHomeomorph e K
  have hF (p : K) : (phi p).val ∈ frontier (e '' K) ↔ p.val ∈ frontier K := by
    change e p.val ∈ frontier (e '' K) ↔ p.val ∈ frontier K
    rw [← isometry_image_frontier]
    exact e.injective.mem_set_image
  let E' : PairModel (e '' K) {p | p.val ∈ frontier (e '' K)} 1 1 :=
    { homeomorph := phi.symm.trans E.homeomorph
      mem_boundary_iff p := by
        have hh : p.val ∈ frontier (e '' K) ↔ (phi.symm p).val ∈ frontier K := by
          simpa only [phi.apply_symm_apply] using hF (phi.symm p)
        exact hh.trans (E.mem_boundary_iff (phi.symm p)) }
  exact ⟨e '' K, hK.image e.continuous, ⟨E'⟩⟩

/-- The established actual forward producer gives precisely this physical
one-handle, with no replacement arbitrary boundary subset. -/
theorem embeddedOneHandle_of_alternatingPair (Gamma : SurfaceGroup) (n : ℕ)
    (h : alternatingPair Gamma n) : embeddedOneHandle (OrbitSurface Gamma) := by
  let := nativeMetric Gamma
  obtain ⟨_, _, _, _, _, N, _, _, _, _, _, _, hD⟩ :=
    ActualHandle.exists_alternating_genus_one_neighborhood Gamma n h
  obtain ⟨D, _, _, _, _, hPair⟩ := hD univ isOpen_univ (subset_univ _)
  exact ⟨D.region, D.compact, hPair⟩

/-- Exact relation to the EXISTING broader geometric occurrence predicate:
only this direction is proved, with the original physical boundary supplied. -/
theorem embeddedOneHandle_compactPositivePiece {X : Type} [TopologicalSpace X]
    (h : embeddedOneHandle X) : Handles.compactPositivePiece X := by
  obtain ⟨K, hK, hE⟩ := h
  exact ⟨K, hK, {p | p.val ∈ frontier K}, 1, 1, zero_lt_one, hE⟩

/-- A fixed DENSE actual frame family detects EVERY genuine physical
one-handle. The reverse uses the true forward compact producer and the SAME
nativeReframe isometry, including original physical-frontier transport. -/
theorem embeddedOneHandle_iff_dense_alternating (D : Set PSL2) (hD : Dense D)
    (Gamma : SurfaceGroup) :
    embeddedOneHandle (OrbitSurface Gamma) ↔
      ∃ h ∈ D, ∃ n : ℕ, alternatingPair (reframedSurface Gamma h) n := by
  let := nativeMetric Gamma
  constructor
  · rintro ⟨K, hK, ⟨E⟩⟩
    obtain ⟨h0, V, hVo, h0V, hVg⟩ := actual_handle_open_frame_witness Gamma K hK E
    obtain ⟨h, hDh, hVh⟩ := hD.exists_mem_open hVo ⟨h0, h0V⟩
    obtain ⟨n, hn⟩ := hVg h hVh
    exact ⟨h, hDh, n, hn⟩
  · rintro ⟨h, _, n, hn⟩
    let := nativeMetric (reframedSurface Gamma h)
    exact embeddedOneHandle_of_isometry (nativeReframe Gamma h).symm
      (embeddedOneHandle_of_alternatingPair (reframedSurface Gamma h) n hn)

end WP.V5.Local.ConformalWitness.HandleDetection
