import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.LocalComplement
import Papers.WP.Proof.Local.ConformalWitness.OneBoundaryAtlas.ActualAtlas
import Papers.WP.Proof.Topology.StandardOrientableGenus

/-! Genuine local-to-AMBIENT nonseparation for the actual two canonical
circles in a compact embedded handle with its true physical frontier. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.NonseparatingCurves

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.V5.Local.ConformalWitness.ShortNetwork
open WP.Topology.CanonicalOrientableEuler WP.Topology.CanonicalOrientableBoundary
open WP.External.ShortLoopStraighteningGeometry
open WP.Topology

/-- The actual given pair homeomorphism, with the stock identity polygon bridge. -/
def handleHomeomorph {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1) : K ≃ₜ Model 1 1 :=
  E.homeomorph.trans (StandardOrientable.orientableModelHomeomorph 1 1 (Or.inl le_rfl))

/-- Every point keeps the original inclusion into the SAME ambient surface. -/
def handleCircle {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (f : C(LoopCircle, Model 1 1)) : C(LoopCircle, X) :=
  ⟨fun t => ((handleHomeomorph K E).symm (f t)).val,
    continuous_subtype_val.comp ((handleHomeomorph K E).symm.continuous.comp f.continuous)⟩

@[simp] theorem handleCircle_apply {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (f : C(LoopCircle, Model 1 1)) (t : LoopCircle) :
    handleCircle K E f t = ((handleHomeomorph K E).symm (f t)).val := rfl

theorem handleHomeomorph_boundary {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1) (p : K) :
    p.val ∈ frontier K ↔ handleHomeomorph K E p ∈ freeSideSet 1 1 :=
  (E.mem_boundary_iff p).trans
    (StandardOrientable.orientableModel_boundary 1 1 (Or.inl le_rfl) (E.homeomorph p))

theorem handleCircle_isEmbedding {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (f : C(LoopCircle, Model 1 1)) (hf : IsEmbedding f) :
    IsEmbedding (handleCircle K E f) :=
  IsEmbedding.subtypeVal.comp ((handleHomeomorph K E).symm.isEmbedding.comp hf)

theorem handleCircle_range_interior {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (f : C(LoopCircle, Model 1 1)) (hb : ∀ t, f t ∉ freeSideSet 1 1) :
    range (handleCircle K E f) ⊆ interior K := by
  rintro p ⟨t, rfl⟩
  rw [← self_sdiff_frontier K]
  refine ⟨((handleHomeomorph K E).symm (f t)).property, ?_⟩
  intro h
  exact hb t (by simpa only [Homeomorph.apply_symm_apply] using
    (handleHomeomorph_boundary K E ((handleHomeomorph K E).symm (f t))).mp h)

/-- Connectedness of the literal canonical interior complement is transported
through the GIVEN pair and ORIGINAL subtype inclusion, not inferred by rank. -/
theorem handleCircle_local_connected {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (f : C(LoopCircle, Model 1 1))
    (hc : IsConnected (freeSideSet 1 1 ∪ range f)ᶜ) :
    IsConnected (interior K \ range (handleCircle K E f)) := by
  let e := handleHomeomorph K E
  let g : Model 1 1 → X := fun p => (e.symm p).val
  have hg : Continuous g := continuous_subtype_val.comp e.symm.continuous
  have himage : g '' (freeSideSet 1 1 ∪ range f)ᶜ =
      interior K \ range (handleCircle K E f) := by
    ext p
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqb : q ∉ freeSideSet 1 1 := fun h => hq (Or.inl h)
      have hi : g q ∈ interior K := by
        rw [← self_sdiff_frontier K]
        refine ⟨(e.symm q).property, ?_⟩
        intro h
        have hbq := (handleHomeomorph_boundary K E (e.symm q)).mp h
        change e (e.symm q) ∈ freeSideSet 1 1 at hbq
        exact hqb (by simpa only [Homeomorph.apply_symm_apply] using hbq)
      refine ⟨hi, ?_⟩
      rintro ⟨t, ht⟩
      have he : e.symm (f t) = e.symm q := Subtype.ext ht
      exact hq (Or.inr ⟨t, e.symm.injective he⟩)
    · rintro ⟨hp, hpf⟩
      let x : K := ⟨p, interior_subset hp⟩
      refine ⟨e x, ?_, by simp only [g, Homeomorph.symm_apply_apply]; rfl⟩
      intro h
      rcases h with h | ⟨t, ht⟩
      · exact ((handleHomeomorph_boundary K E x).mpr h).2 hp
      · exact hpf ⟨t, by change (e.symm (f t)).val = p; rw [ht]; simp [x]⟩
  rw [← himage]
  exact hc.image g hg.continuousOn


/-- The WHOLE one-point intersection survives the actual embedding, with no
ambient cancellation or injectivity premise on a fundamental group. -/
theorem actual_two_handle_circles_only_root {X : Type} [TopologicalSpace X] (K : Set X)
    (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
    (x y : LoopCircle)
    (he : handleCircle K E loopA.circleMap x = handleCircle K E loopB.circleMap y) :
    x = Quot.mk loopCircleEndpoint 0 ∧ y = Quot.mk loopCircleEndpoint 0 := by
  have hs : (handleHomeomorph K E).symm (loopA.circleMap x) =
      (handleHomeomorph K E).symm (loopB.circleMap y) := Subtype.ext he
  exact loopA_loopB_only_root x y ((handleHomeomorph K E).symm.injective hs)


/-- SAME actual quotient: a real connected OPEN local complement gives global
path connected complement by the previously proved first-hit argument. -/
theorem actual_handleCircle_nonseparating (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1)
      (f : C(LoopCircle, Model 1 1))
      (_hb : ∀ t, f t ∉ freeSideSet 1 1)
      (_hc : IsConnected (freeSideSet 1 1 ∪ range f)ᶜ),
      IsPathConnected (range (handleCircle K E f))ᶜ := by
  let := nativeMetric Gamma
  intro K _hK E f hb hc
  let := actualAmbientChartedSpace Gamma
  let := ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := OrbitSurface Gamma)
  have hC : IsCompact (range (handleCircle K E f)) :=
    isCompact_range (handleCircle K E f).continuous
  have hOpen : IsOpen (interior K \ range (handleCircle K E f)) :=
    isOpen_interior.sdiff hC.isClosed
  exact actual_complement_pathConnected Gamma _ hC.isClosed
    ⟨_, ⟨Quot.mk loopCircleEndpoint 0, rfl⟩⟩ (interior K) isOpen_interior
    (handleCircle_range_interior K E f hb)
    (hOpen.isConnected_iff_isPathConnected.mp (handleCircle_local_connected K E f hc))

/-- Both concrete ORIGINAL handle circles remain nonseparating in the entire
actual ambient quotient. No ambient pi1, peripheral or geodesic claim is hidden. -/
theorem actual_two_handle_circles_nonseparating (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (_hK : IsCompact K)
      (E : StandardOrientable.PairModel K {p | p.val ∈ frontier K} 1 1),
      IsEmbedding (handleCircle K E loopA.circleMap) ∧
      IsEmbedding (handleCircle K E loopB.circleMap) ∧
      (range (handleCircle K E loopA.circleMap) ⊆ interior K) ∧
      (range (handleCircle K E loopB.circleMap) ⊆ interior K) ∧
      IsPathConnected (range (handleCircle K E loopA.circleMap))ᶜ ∧
      IsPathConnected (range (handleCircle K E loopB.circleMap))ᶜ := by
  let := nativeMetric Gamma
  intro K _hK E
  exact ⟨handleCircle_isEmbedding K E _ loopA_isEmbedding,
    handleCircle_isEmbedding K E _ loopB_isEmbedding,
    handleCircle_range_interior K E _ loopA_avoids_free_boundary,
    handleCircle_range_interior K E _ loopB_avoids_free_boundary,
    actual_handleCircle_nonseparating Gamma K _hK E _
      loopA_avoids_free_boundary loopA_local_complement_connected,
    actual_handleCircle_nonseparating Gamma K _hK E _
      loopB_avoids_free_boundary loopB_local_complement_connected⟩

end WP.V5.Local.ConformalWitness.NonseparatingCurves
