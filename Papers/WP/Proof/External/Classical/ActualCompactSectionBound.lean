import Papers.WP.Proof.External.Classical.ActualDisjointSectionProducts

/-! The actual compact supports of the integral cutoffs control the length
of a section outside a neighborhood of its zero set. -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped ContDiff Topology
namespace WP.Geometry.Cohomology

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealChartPoint d)}
    {L M : OpenComplexLineFrames C}

/-- Each chart point is represented on a compact support, allowing the point
itself when its chart carries the cutoff. -/
def OpenAtlasIntegralCutoff.Covers (R : OpenAtlasIntegralCutoff C) : Prop :=
  ∀ i x, x ∈ C.chart i → x ∈ tsupport (R.weight i) ∨
    ∃ a, C.source a = i ∧ x ∈ C.overlap a ∧ C.arrow a x ∈ tsupport (R.weight (C.target a))

/-- A smooth trivializing section on an invariant open neighborhood of the zeros. -/
structure SectionAlongZeros (s : OpenLineSection L) (M : OpenComplexLineFrames C) where
  U : I → Set (RealChartPoint d)
  isOpen : ∀ i, IsOpen (U i)
  invariant : ∀ a x, x ∈ C.overlap a → (x ∈ U (C.source a) ↔ C.arrow a x ∈ U (C.target a))
  contains : ∀ i x, x ∈ C.chart i → s.coord i x = 0 → x ∈ U i
  coord : I → RealChartPoint d → ℂ
  smooth : ∀ i, ContDiffOn ℝ ∞ (coord i) (U i)
  live : ∀ i x, x ∈ U i → coord i x ≠ 0
  transform : ∀ a x, x ∈ C.overlap a → x ∈ U (C.source a) →
    M.changeFrame a x * coord (C.source a) x = coord (C.target a) (C.arrow a x)

namespace SectionAlongZeros

variable {s : OpenLineSection L} (t : SectionAlongZeros s M)
    {J : Type} [Fintype J] (P : OpenComplexLinePartition L J)

theorem exists_bound [Finite I] (R : OpenAtlasIntegralCutoff C) (hr : R.Covers) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i x, x ∈ C.chart i → x ∉ t.U i → ε ≤ s.size P i x := by
  let K := ⋃ i, s.size P i '' (tsupport (R.weight i) \ t.U i)
  have hc : IsCompact K := isCompact_iUnion fun i =>
    ((R.compact i).diff (t.isOpen i)).image_of_continuousOn
      ((s.size_smooth P i).continuousOn.mono (fun _ hx => R.subordinate i hx.1))
  have mem (i : I) (x : RealChartPoint d) (hx : x ∈ C.chart i) (hn : x ∉ t.U i) :
      s.size P i x ∈ K := by
    rcases hr i x hx with h | ⟨a, rfl, h, ha⟩
    · exact mem_iUnion.mpr ⟨i, x, ⟨h, hn⟩, rfl⟩
    exact mem_iUnion.mpr ⟨_, _, ⟨ha, mt (t.invariant a x h).mpr hn⟩,
      (s.size_transform P a x h).symm⟩
  rcases K.eq_empty_or_nonempty with he | he
  · exact ⟨1, one_pos, fun i x hx hn => (he ▸ mem i x hx hn : _ ∈ (∅ : Set ℝ)).elim⟩
  obtain ⟨ε, hε, hm⟩ := hc.exists_isMinOn he (continuousOn_id (s := K))
  refine ⟨ε, ?_, fun i x hx hn => hm (mem i x hx hn)⟩
  obtain ⟨i, x, ⟨hx, hn⟩, rfl⟩ := mem_iUnion.mp hε
  have h := R.subordinate i hx
  exact s.size_pos P h (mt (t.contains i x h) hn)

end SectionAlongZeros

end WP.Geometry.Cohomology
