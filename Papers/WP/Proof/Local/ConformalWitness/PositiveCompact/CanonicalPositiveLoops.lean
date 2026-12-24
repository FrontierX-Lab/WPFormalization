import Papers.WP.Proof.Local.ConformalWitness.PositiveCompact.ActualCurves

/-! OWN actual essential/metric-positive first-handle circles, at every genus,
using the GIVEN physical pair and original canonical arc parameters. -/

noncomputable section
open Set Topology

namespace WP.V5.Local.ConformalWitness.PositiveCompact

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ShortNetwork WP.V5.Local.ConformalWitness.NonseparatingCurves
open WP.V5.Local.ConformalWitness.LoopSeparation
open WP.Topology.StandardOrientable WP.Topology.CanonicalOrientableEuler
open WP.Topology.CanonicalOrientableBoundary
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry

/-- Generic ORIGINAL canonical paired loop arcs remain actual simple,
nonseparating, non-null/non-peripheral metric-positive loops after the SAME
physical compact-pair embedding. The original curve, not a chosen basis, is
what every output statement refers to. -/
theorem included_canonical_loop_properties (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (hvalid : 1 ≤ p ∨ 1 ≤ b)
      (E : PairModel K {x | x.val ∈ frontier K} p b)
      (e : Edge p b) (hs : start e = none) (hf : finish e = none)
      (_hfree : ∀ j : Fin b, e ≠ .h j),
      let f := loopOfArc p b hvalid e (hs.trans hf.symm)
      let g := genusLoop K p b hvalid E f
      g.Simple ∧ IsPathConnected g.traceᶜ ∧
        IsEmpty (DiskBoundedBy g) ∧ IsEmpty (CuspEndBoundedBy g) ∧
        g.PositiveHomotopyLength ∧
        ∀ t, g.map t = ((genusPairHomeomorph K p b hvalid E).symm (arc p b e t)).val := by
  let := nativeMetric Gamma
  intro K p b hvalid E e hs hf hfree
  let f := loopOfArc p b hvalid e (hs.trans hf.symm)
  let g := genusLoop K p b hvalid E f
  have hsimple : f.Simple := simple_of_circleMap_injective f
    (loopOfArc_circle_injective p b hvalid e (hs.trans hf.symm))
  have hb : f.trace ⊆ (freeSideSet p b)ᶜ := by
    rintro x ⟨t, rfl⟩
    exact loop_arc_avoids_free_boundary p b hvalid e hs hf hfree t
  have hc : IsConnected (freeSideSet p b ∪ f.trace)ᶜ := by
    apply skeleton_subset_complement_connected p b hvalid _
    apply union_subset (free_boundary_subset_skeleton p b)
    rintro x ⟨t, rfl⟩
    exact arc_mem_skeleton p b e t
  have hgs : g.Simple := genusLoop_simple K p b hvalid E f hsimple
  have hgc : IsPathConnected g.traceᶜ :=
    actual_genusLoop_nonseparating Gamma K p b hvalid E f hb hc
  have hde := no_disk_or_cusp_of_nonseparating g hgc
  have hp : g.PositiveHomotopyLength :=
    WP.V5.Local.ConformalWitness.ActualPositive.actual_simple_no_disk_no_end_positive
      Gamma g hgs hde.1 hde.2
  exact ⟨hgs, hgc, hde.1, hde.2, hp, fun _ => rfl⟩

/-- The two literal first handle loops, for EVERY positive genus and ANY
boundary count. Static CrossAt, broad arbitrary-B extraction and any
probability/statistical conclusion are deliberately not asserted here. -/
theorem actual_first_handle_positive (Gamma : SurfaceGroup) :
    letI := nativeMetric Gamma
    ∀ (K : Set (OrbitSurface Gamma)) (p b : ℕ) (hp : 0 < p)
      (E : PairModel K {x | x.val ∈ frontier K} p b),
      let f := genusLoop K p b (Or.inl hp) E
        (loopOfArc p b (Or.inl hp) (.a ⟨0, hp⟩) rfl)
      let g := genusLoop K p b (Or.inl hp) E
        (loopOfArc p b (Or.inl hp) (.b ⟨0, hp⟩) rfl)
      f.Simple ∧ g.Simple ∧ IsPathConnected f.traceᶜ ∧ IsPathConnected g.traceᶜ ∧
        f.PositiveHomotopyLength ∧ g.PositiveHomotopyLength := by
  let := nativeMetric Gamma
  intro K p b hp E
  have ha := included_canonical_loop_properties Gamma K p b (Or.inl hp) E
    (.a ⟨0, hp⟩) rfl rfl (fun _ h => by cases h)
  have hb := included_canonical_loop_properties Gamma K p b (Or.inl hp) E
    (.b ⟨0, hp⟩) rfl rfl (fun _ h => by cases h)
  exact ⟨ha.1, hb.1, ha.2.1, hb.2.1, ha.2.2.2.2.1, hb.2.2.2.2.1⟩

end WP.V5.Local.ConformalWitness.PositiveCompact
