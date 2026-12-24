import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedFundamentalIntegral
import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasChernPullback

/-! Full inclusions of real chart presentations and transport of compactly supported cutoffs. -/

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


structure FullInclusion (R : P.Pairs) (S : Q.Pairs)
    (F : OpenSmoothChartMap (realDiagram R) (realDiagram S)) : Prop where
  identity : ∀ i, F.onChart i = id
  domain : ∀ i, (P i).coordinates.domain = (Q (F.onIndex i)).coordinates.domain
  hom : ∀ (i j : Index Y) (x y : Model d), x ∈ (P i).coordinates.domain →
    y ∈ (P j).coordinates.domain →
    Nonempty ((P.curve i x ⟶ P.curve j y) ≃ (Q.curve (F.onIndex i) x ⟶ Q.curve (F.onIndex j) y))
  cover : ∀ (j : Index Z) (y : Model d), y ∈ (Q j).coordinates.domain →
    ∃ (i : Index Y) (x : Model d), x ∈ (P i).coordinates.domain ∧
      Nonempty (Q.curve j y ⟶ Q.curve (F.onIndex i) x)

namespace FullInclusion
variable {R : P.Pairs} {S : Q.Pairs} {F : OpenSmoothChartMap (realDiagram R) (realDiagram S)}
    (h : FullInclusion R S F) {N : ℕ}


def transport (u : Cutoff P) : Cutoff Q where
  target := F.onIndex u.target
  support := u.support
  compact := u.compact
  inside := by rw [← h.domain]; exact u.inside
  weight := u.weight
  smooth := u.smooth
  nonneg := u.nonneg
  supported := u.supported

def push (U : FiniteCover P N) : FiniteCover Q N where
  piece a := h.transport (U.piece a)
  covers j y hy := by
    obtain ⟨i,x,hx,⟨b⟩⟩ := h.cover j y hy
    obtain ⟨a,⟨z,w⟩,hw⟩ := U.covers i x hx
    let e := (h.hom i (U.piece a).target x z.val hx ((U.piece a).inside z.property)).some
    exact ⟨a,⟨z,b ≫ e w⟩,hw⟩

end FullInclusion

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
