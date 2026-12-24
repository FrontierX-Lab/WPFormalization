import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeEntry

/-! The remaining chart comparison concerns only two ways of integrating
the square on the fibre. No determinant curvature occurs in the input. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Set Metric InnerProductSpace
open scoped ContDiff Topology Real

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving

namespace FibreIntegral

namespace Relative

open WP.Geometry.Cohomology WP.External.TopPairing Collision Collision.FibrePatch
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits

variable {g n M N u v : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}
    (J : Adapted F U V D (dimension_succ hr)) (ho : Oriented D)

open AtlasUnion

variable {A : DetFrames P} {C : Charts A u v} (T : Potentials C)
    (b : Connections S) (t : LogConnection R A)

include J ho in
theorem square_test
    (ht : let β := (realDiagram S).wedge (b 0).curvature (b 0).curvature
      ∀ j, ∀ᵐ x, SummableAt (dimension_succ hr) V D β j x ∧
        (let I := (U.normalized R j).target
         let w := (U.normalized R j).realWeight x
         (w = 0 ∧ ∀ i l, entries (dimension_succ hr) V D β j x i l = 0) ∨
         (x ∈ (realDiagram R).chart I ∧ ∃ H : AtPoint R T I x, ∀ i l,
          entries (dimension_succ hr) V D β j x i l =
            w * H.integral (along R I x i) (along R I x l)))) :
    SquareTest F U V b t := by
  apply Moving.square (hr := hr) J ho T b t
  intro β j
  filter_upwards [ht j] with x hx
  refine ⟨hx.1, fun i l => ?_⟩
  rcases hx.2 with ⟨hw, h⟩ | ⟨hy, H, h⟩
  · rw [h, hw, zero_mul]
  · rw [entry_eq R T _ x hy H, h]

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
