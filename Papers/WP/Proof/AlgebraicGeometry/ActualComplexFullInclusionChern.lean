import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernFrameIso
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFullInclusionPairing

/-! Chern classes of line frames under a full chart inclusion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g n}
  {P : Pieces Y d} {Q : Pieces Z d}


namespace FullInclusion
variable {R : P.Pairs} {S : Q.Pairs} {F : OpenSmoothChartMap (realDiagram R) (realDiagram S)}
    (h : FullInclusion R S F) {N : ℕ}


include h in
theorem pullback_chern {L : OpenComplexLineFrames (realDiagram R)}
    {M : OpenComplexLineFrames (realDiagram S)}
    (a : OpenComplexLineConnection (realDiagram R) L)
    (b : OpenComplexLineConnection (realDiagram S) M)
    (he : ∀ i x, x ∈ (realDiagram R).overlap i →
      M.changeFrame (F.onArrow i) x = L.changeFrame i x) :
    F.pullbackQuotient 2 b.firstChernQuotient = a.firstChernQuotient := by
  rw [F.firstChernQuotient_pullback]
  let e : OpenComplexLineFrameIso (F.pullbackLineFrames M) L :=
    { scalar := fun _ _ => 1
      smooth := fun _ => contDiffOn_const
      nonzero := fun _ _ _ => one_ne_zero
      compatible := by
        intro i x hx
        change M.changeFrame (F.onArrow i) (F.onChart _ x) * 1 = L.changeFrame i x * 1
        rw [h.identity, id_eq, he i x hx] }
  exact e.firstChernQuotient_eq _ _

end FullInclusion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
