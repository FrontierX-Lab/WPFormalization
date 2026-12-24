import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreMixedAverage
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalProjection

/-! A test using only the mixed matrix coefficients of the square. -/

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

variable {g n M N : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}
    [∀ i, LocallyOfFiniteType (Y i).ground] [∀ j, LocallyOfFiniteType (Z j).ground]
    {P : Pieces Y (WP.dimension g n)} {Q : Pieces Z (WP.dimension g (n + 1))}
    {R : P.Pairs} {S : Q.Pairs}
    {F : OpenSmoothChartMap (realDiagram S) (realDiagram R)}
    {U : FiniteCover P N} {V : FiniteCover Q M}
    {D : Subdivision (WP.dimension g (n + 1)) M N} {hr : 2 < 2 * g + n}
    (J : Adapted F U V D (dimension_succ hr)) (ho : Oriented D)

open AtlasUnion

variable {A : DetFrames P} {W : Windows A} (T : Localized W)
    (b : Connections S) (t : LogConnection R A)

include J ho in
theorem local_mixed_test
    (ht : let β := (realDiagram S).wedge (b 0).curvature (b 0).curvature
      ∀ j, ∀ᵐ x, mixedAt (dimension_succ hr) V D β j x ∧
        (let I := (U.normalized R j).target
         let w := (U.normalized R j).realWeight x
         (w = 0 ∧ ∀ i l, entries (dimension_succ hr) V D β j x i l = 0) ∨
         (x ∈ (realDiagram R).chart I ∧ ∃ y hy,
          (changeMap R).onChart I x ∈ (W.patch ((changeMap R).onIndex I) y hy).domain ∧
          ∃ H : Symbol (T.value ((changeMap R).onIndex I) y hy) ((changeMap R).onChart I x),
          ∀ i l,
          entries (dimension_succ hr) V D β j x i l =
            w * H.integral (along R I x i) (along R I x l)))) :
    SquareTest F U V b t := by
  apply J.squareTest (hr := hr) ho b t _
    ⟨(T.connection R).curvature, (T.connection R).differential_curvature⟩
    (FibreCharts.square_form S (b 0))
    (congrArg (DirectSum.of _ 1) (t.firstChernQuotient_eq (T.connection R)))
  intro a ha j
  filter_upwards [ht j] with x hx
  intro α
  let u := U.normalized R j
  let γ := (T.connection R).curvature.val u.target x
  have hw : ∀ i l, entries (dimension_succ hr) V D
      ((realDiagram S).wedge (b 0).curvature (b 0).curvature) j x i l =
      (u.realWeight x • γ) ![Pi.basisFun ℝ _ i,Pi.basisFun ℝ _ l] := by
    intro i l
    change _ = (U.normalized R j).realWeight x * (T.connection R).curvature.val
      (U.normalized R j).target x ![Pi.basisFun ℝ _ i,Pi.basisFun ℝ _ l]
    rcases hx.2 with ⟨hw, h⟩ | ⟨hz, y, hy, hp, H, h⟩
    · exact (h i l).trans (by rw [hw, zero_mul])
    · exact (h i l).trans (congrArg _ (local_entry R T _ x hz hy hp H i l).symm)
  refine (mean_projects (dimension_succ hr) V D _ (q := 2 * a) (by omega)
    (by rw [dimension_succ hr]; omega) j x hx.1 _ hw α).trans ?_
  rw [map_smul, _root_.smul_apply, ContinuousAlternatingMap.smul_apply]
  rfl

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
