import Papers.WP.Proof.AlgebraicGeometry.ActualComplexLineRatio
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSectionCutoffs

/-! Vanishing of products with collision classes on a compact stable-curve atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision

open WP.External.TopPairing Pieces

variable {I A : Type} {d : ℕ} {C : OpenSmoothChartArrows I A (RealModel d)}
    {L M : OpenComplexLineFrames C}


def along (s : OpenLineSection L) (t : OpenLineSection M)
    (hn : ∀ i x, x ∈ C.chart i → s.coord i x ≠ 0 ∨ t.coord i x ≠ 0) : SectionAlongZeros s M where
  U i := C.chart i ∩ (t.coord i) ⁻¹' {0}ᶜ
  isOpen i := (t.smooth i).continuousOn.isOpen_inter_preimage (C.chartOpen i)
    isClosed_singleton.isOpen_compl
  invariant a x hx := by
    change (_ ∧ t.coord (C.source a) x ≠ 0) ↔ (_ ∧ t.coord (C.target a) (C.arrow a x) ≠ 0)
    rw [← t.transform a x hx, and_iff_right (C.overlapSub a hx),
      and_iff_right (C.mapsTo a hx), mul_ne_zero_iff, and_iff_right (M.nonzero a x hx)]
  contains i x hx hs := ⟨hx,(hn i x hx).resolve_left (not_not.mpr hs)⟩
  coord := t.coord
  smooth i := (t.smooth i).mono Set.inter_subset_left
  live _ _ hx := hx.2
  transform a x hx _ := t.transform a x hx

variable {g n N : ℕ} {ι : Type} {Y : ι → Family g n} {P : Pieces Y d}
    (R : P.Pairs) [∀ i, LocallyOfFiniteType (Y i).ground]

variable {L M : OpenComplexLineFrames (realDiagram R)}

theorem separate (U : FiniteCover P N) (w : Weight L) (s : OpenLineSection L)
    (t : SectionAlongZeros s M) (D : OpenComplexLineConnection (realDiagram R) L)
    (E : OpenComplexLineConnection (realDiagram R) M) :
    SeparateCurvatures L M := by
  obtain ⟨ε, he, hb⟩ := uniform_bound R U w s t
  apply (w.outside s ε).separate (w.inside s t ε he hb) D E
  intro i x _
  change 1 ≤ Real.smoothTransition (w.scaled s ε i x) +
    (1 - Real.smoothTransition (w.scaled s ε i x))
  rw [add_sub_cancel]

theorem vanish (U : FiniteCover P N) (w : Weight L) (s : OpenLineSection L)
    (t : SectionAlongZeros s M) (D : OpenComplexLineConnection (realDiagram R) L)
    (E : OpenComplexLineConnection (realDiagram R) M) :
    D.inEvenRing * E.inEvenRing = 0 := by
  obtain ⟨D',E',h⟩ := separate R U w s t D E
  exact D.mul_zero_of_separate_representatives E D' E' h

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Collision
