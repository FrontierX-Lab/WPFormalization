import Papers.WP.Proof.Local.ConformalWitness.AnnulusTail.ActualPeripheral
import Papers.WP.Proof.Local.ConformalWitness.NonseparatingCurves.LocalComplement

/-! Actual compact physical-pair inclusion and ambient complement, at arbitrary
canonical genus/boundary indices. The same K and pair map are preserved. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.PositiveCompact

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.OneBoundaryAtlas
open WP.V5.Local.ConformalWitness.NonseparatingCurves WP.V5.Local.ConformalWitness.LoopSeparation
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableEuler
open WP.Topology.CanonicalOrientableBoundary WP.Topology.SimpleLoopPrimitive

/-- The GIVEN compact pair followed by the stock literal polygon bridge. -/
def genusPairHomeomorph {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b) :
    K ≃ₜ Model p b := E.homeomorph.trans (orientableModelHomeomorph p b hvalid)

/-- Every original loop parameter maps through that GIVEN pair and the
ORIGINAL subtype inclusion. -/
def genusLoop {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b)
    (f : ClosedLoop (Model p b)) : ClosedLoop X :=
  mapLoop ⟨fun q => ((genusPairHomeomorph K p b hvalid E).symm q).val,
    continuous_subtype_val.comp (genusPairHomeomorph K p b hvalid E).symm.continuous⟩ f

theorem genusPairHomeomorph_boundary {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b) (x : K) :
    x.val ∈ frontier K ↔ genusPairHomeomorph K p b hvalid E x ∈ freeSideSet p b :=
  (E.mem_boundary_iff x).trans (orientableModel_boundary p b hvalid (E.homeomorph x))

theorem genusLoop_simple {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b)
    (f : ClosedLoop (Model p b)) (hf : f.Simple) : (genusLoop K p b hvalid E f).Simple := by
  intro s hs t ht he
  apply hf hs ht
  exact (genusPairHomeomorph K p b hvalid E).symm.injective (Subtype.ext he)

theorem genusLoop_trace_interior {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b)
    (f : ClosedLoop (Model p b)) (hb : f.trace ⊆ (freeSideSet p b)ᶜ) :
    (genusLoop K p b hvalid E f).trace ⊆ interior K := by
  rintro x ⟨t, rfl⟩
  rw [← self_sdiff_frontier K]
  refine ⟨((genusPairHomeomorph K p b hvalid E).symm (f.map t)).property, ?_⟩
  intro h
  exact hb ⟨t, rfl⟩ (by simpa only [Homeomorph.apply_symm_apply] using
    (genusPairHomeomorph_boundary K p b hvalid E
      ((genusPairHomeomorph K p b hvalid E).symm (f.map t))).mp h)

/-- Whole connected local complement is transported through the original K,
with its physical ambient frontier and literal included loop trace. -/
theorem genusLoop_local_connected {X : Type} [TopologicalSpace X] (K : Set X) (p b : ℕ)
    (hvalid : 1 ≤ p ∨ 1 ≤ b) (E : PairModel K {x | x.val ∈ frontier K} p b)
    (f : ClosedLoop (Model p b)) (hc : IsConnected (freeSideSet p b ∪ f.trace)ᶜ) :
    IsConnected (interior K \ (genusLoop K p b hvalid E f).trace) := by
  let e := genusPairHomeomorph K p b hvalid E
  let F : Model p b → X := fun q => (e.symm q).val
  have hF : Continuous F := continuous_subtype_val.comp e.symm.continuous
  have hi : Function.Injective F := Subtype.val_injective.comp e.symm.injective
  have himage : F '' (freeSideSet p b ∪ f.trace)ᶜ =
      interior K \ (genusLoop K p b hvalid E f).trace := by
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqb : q ∉ freeSideSet p b := fun h => hq (Or.inl h)
      have hx : F q ∈ interior K := by
        rw [← self_sdiff_frontier K]
        refine ⟨(e.symm q).property, ?_⟩
        intro h
        have hh := (genusPairHomeomorph_boundary K p b hvalid E (e.symm q)).mp h
        change e (e.symm q) ∈ freeSideSet p b at hh
        exact hqb (by simpa only [Homeomorph.apply_symm_apply] using hh)
      refine ⟨hx, ?_⟩
      rintro ⟨t, ht⟩
      exact hq (Or.inr ⟨t, hi ht⟩)
    · rintro ⟨hx, hxf⟩
      let q : K := ⟨x, interior_subset hx⟩
      refine ⟨e q, ?_, by simp only [F, Homeomorph.symm_apply_apply]; rfl⟩
      intro h
      rcases h with h | ⟨t, ht⟩
      · exact ((genusPairHomeomorph_boundary K p b hvalid E q).mpr h).2 hx
      · apply hxf
        refine ⟨t, ?_⟩
        change (e.symm (f.map t)).val = x
        rw [ht]
        exact congrArg Subtype.val (e.symm_apply_apply q)
  rw [← himage]
  exact hc.image F hF.continuousOn

/-- SAME actual surface, all genus/boundary indices: the genuine connected
open local complement gives the WHOLE ambient path-connected complement. -/
theorem actual_genusLoop_nonseparating (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
      (E : PairModel K {x | x.val ∈ frontier K} p b) (f : ClosedLoop (Model p b))
      (_hb : f.trace ⊆ (freeSideSet p b)ᶜ)
      (_hc : IsConnected (freeSideSet p b ∪ f.trace)ᶜ),
      IsPathConnected (genusLoop K p b hvalid E f).traceᶜ := by
  let := nativeMetric Gamma
  intro K p b hvalid E f hb hc
  let := actualAmbientChartedSpace Gamma
  let := ChartedSpace.locallyPathConnectedSpace (H := ℂ) (M := OrbitSurface Gamma)
  have hC : IsCompact (genusLoop K p b hvalid E f).trace :=
    isCompact_range (genusLoop K p b hvalid E f).map.continuous
  have hopen : IsOpen (interior K \ (genusLoop K p b hvalid E f).trace) :=
    isOpen_interior.sdiff hC.isClosed
  exact actual_complement_pathConnected Gamma _ hC.isClosed ⟨_, ⟨0, rfl⟩⟩
    (interior K) isOpen_interior (genusLoop_trace_interior K p b hvalid E f hb)
    (hopen.isConnected_iff_isPathConnected.mp (genusLoop_local_connected K p b hvalid E f hc))

end WP.V5.Local.ConformalWitness.PositiveCompact
