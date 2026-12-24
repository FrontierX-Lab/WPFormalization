import Papers.WP.Proof.Local.WeilPetersson.UnmarkedFricke.ActualZeroFrickeCompactWords
import Papers.WP.Proof.Geometry.NativeCoherentLift.CompactNativeDirichlet
import Papers.WP.Proof.Local.ConformalWitness.CuspDiskFamily.NativePointArea
import Papers.WP.Proof.Local.WeilPetersson.RawFricke.PeripheralBorel

/-! The genuine closed Fricke quotient has a compact original Dirichlet
cell, whose boundedness persists locally in the raw Fricke topology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedWP.TraceCoordinates (liftHomeomorph)
open WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily (actual_lift_total_area)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet

variable {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val 0)

private theorem closed_original_markedQuotient_compact
    (ρ : MarkedRepresentation P (fun _ => 0)) :
    CompactSpace (WP.V5.Local.Representation.OrbitSurface (markedImage ρ)) := by
  let Γ := markedImage ρ
  let l := surfaceLift Γ
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  have hArea : OrbitSurface.area l.group univ ≠ ⊤ :=
    (actual_lift_total_area Γ l).trans_ne (actual_zero_fricke_finite_complete_area P ρ)
  have hEmpty : parabolicThinPart l.group (1 / 8) = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro x
    rintro ⟨z, _, a, ha, hT, _⟩
    have hOne : (l.equivalence a : PSL2) ≠ 1 := by
      intro h
      apply ha
      apply l.equivalence.injective
      exact Subtype.ext (by rw [map_one]; exact h)
    have hPar : IsParabolicPSL (l.equivalence a : PSL2) := by
      refine (isParabolicPSL_iff_originalAbsoluteTrace _).mpr ⟨hOne, ?_⟩
      rw [← l.projects a, originalAbsoluteTrace_project]
      exact hT
    obtain ⟨b, hb⟩ := (l.equivalence a).property
    have hB : IsParabolicPSL (ρ.val.hom b) := hb.symm ▸ hPar
    obtain ⟨j, _⟩ := (ρ.property.cusps b).mp hB
    exact Fin.elim0 j
  have hCompact := isCompact_deepParabolicTruncation l.group hArea (1 / 8) (by norm_num)
  rw [deepParabolicTruncation, hEmpty, compl_empty] at hCompact
  let : CompactSpace (OrbitSurface l.group) := ⟨hCompact⟩
  exact (liftHomeomorph Γ l).compactSpace

set_option maxHeartbeats 900000 in
-- The compact tube and the original Klein comparison share dependent geometric instances.
/-- Nearby closed marked holonomies have a single genuinely bounded
closed center Dirichlet cell. -/
theorem actual_closed_marked_fricke_locally_bounded_dirichlet
    (ρ₀ : MarkedRepresentation P (fun _ => 0)) :
    ∃ (U : Set (MarkedRepresentation P (fun _ => 0))) (r : ℝ),
      IsOpen U ∧ ρ₀ ∈ U ∧ ∀ ρ ∈ U,
        nativeClosedDirichlet ρ.val.hom.range ⊆ closedBall UpperHalfPlane.I r := by
  classical
  let o : ℍ := UpperHalfPlane.I
  let : DiscreteTopology ρ₀.val.hom.range := ρ₀.property.discrete
  let : CompactSpace (WP.V5.Local.Representation.OrbitSurface
      (nativeSurfaceGroup ρ₀.val.hom.range ρ₀.property.torsionFree)) :=
    closed_original_markedQuotient_compact P ρ₀
  have hD := (compact_native_closed_dirichlet_finite ρ₀.val.hom.range ρ₀.property.torsionFree).1
  obtain ⟨B, hB⟩ := (isBounded_iff_subset_ball o).mp hD.isBounded
  let r := max B 0 + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hBr : B ≤ r := by dsimp [r]; linarith only [le_max_left B (0 : ℝ)]
  let Q : Set (MarkedRepresentation P (fun _ => 0) × ℍ) :=
    ⋃ w : Deck R.val, {p | dist p.2 (p.1.val.hom w • o) < dist p.2 o}
  have hQ : IsOpen Q := by
    apply isOpen_iUnion
    intro w
    have hE : Continuous (fun p : MarkedRepresentation P (fun _ => 0) × ℍ =>
        p.1.val.hom w) := (continuous_representation_evaluation R w).comp
      (continuous_subtype_val.comp continuous_fst)
    exact isOpen_lt (continuous_snd.dist (hE.smul continuous_const))
      (continuous_snd.dist continuous_const)
  have hBase : {ρ₀} ×ˢ sphere o r ⊆ Q := by
    rintro ⟨ρ, z⟩ ⟨hρ, hz⟩
    have hEq : ρ = ρ₀ := hρ
    subst ρ
    apply mem_iUnion.mpr
    by_contra! h
    have hDir : z ∈ nativeClosedDirichlet ρ₀.val.hom.range := by
      intro a
      obtain ⟨w, hw⟩ := a.property
      have hw' := h w
      change ¬ dist z (ρ₀.val.hom w • o) < dist z o at hw'
      change dist z o ≤ dist z ((a : PSL2) • o)
      rw [← hw]
      exact le_of_not_gt hw'
    have he : dist z o = r := mem_sphere.mp hz
    have hLt : dist z o < B := mem_ball.mp (hB hDir)
    rw [he] at hLt
    exact (not_lt_of_ge hBr) hLt
  obtain ⟨U, V, hU, _, hρ, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere o r) hQ hBase
  refine ⟨U, r, hU, hρ (mem_singleton _), ?_⟩
  intro ρ hρU z hz
  by_contra hFar
  have hFar' : r < dist z o := lt_of_not_ge (fun h => hFar (mem_closedBall.mpr h))
  let f (t : Icc (0 : ℝ) 1) := dist (kleinSegment o z t) o
  have hf : Continuous f :=
    ((continuous_kleinSegment o).comp (continuous_const.prodMk continuous_id)).dist continuous_const
  have h0 : (0 : ℝ) ∈ range f :=
    ⟨⟨0, by norm_num⟩, by simp only [f, kleinSegment_zero, dist_self]⟩
  have h1 : dist z o ∈ range f := ⟨⟨1, by norm_num⟩, by simp only [f, kleinSegment_one]⟩
  obtain ⟨t, ht⟩ := (isPreconnected_range hf).ordConnected.out h0 h1 ⟨hr.le, hFar'.le⟩
  let y := kleinSegment o z t
  have hPair : (ρ, y) ∈ U ×ˢ V := ⟨hρU, hV (mem_sphere.mpr ht)⟩
  obtain ⟨w, hw⟩ := mem_iUnion.mp (hUV hPair)
  let a : ρ.val.hom.range := ⟨ρ.val.hom w, mem_range_self w⟩
  change dist y ((a : PSL2) • o) < dist y o at hw
  have hStart : dist o o ≤ dist o (a • o) := by rw [dist_self]; exact dist_nonneg
  have hy : dist y o ≤ dist y (a • o) := by
    apply (dist_le_iff_klein_halfplane o (a • o) y).mpr
    dsimp only [y]
    rw [klein_kleinSegment]
    exact convex_klein_halfplane o (a • o)
      ((dist_le_iff_klein_halfplane o (a • o) o).mp hStart)
      ((dist_le_iff_klein_halfplane o (a • o) z).mp (hz a))
      (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
  exact (not_lt_of_ge hy) hw

end WP.V5.Local.BorderedSource
