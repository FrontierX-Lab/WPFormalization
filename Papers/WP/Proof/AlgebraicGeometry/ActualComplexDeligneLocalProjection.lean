import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneLocalCurvature
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexFibreRelativeSquareTest

/-! A local symbol suffices at almost every point with nonzero weight. The
symbol may be chosen on any window containing that point. -/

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

section Entries

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {k : DetFrames P} {W : Windows k}
    (R : P.Pairs) (T : Localized W) (i : Index Y) (z : RealModel d)

theorem local_entry (hz : z ∈ (realDiagram R).chart i)
    {x} (hx : x ∈ (P ((changeMap R).onIndex i)).coordinates.domain)
    (hy : (changeMap R).onChart i z ∈ (W.patch _ x hx).domain)
    (H : Symbol (T.value _ x hx) ((changeMap R).onChart i z)) (j l : Fin (2 * d)) :
    (T.connection R).curvature.val i z
      ![Pi.basisFun ℝ (Fin (2 * d)) j, Pi.basisFun ℝ (Fin (2 * d)) l] =
        H.integral (along R i z j) (along R i z l) := by
  have hs := (T.smooth _ x hx).contDiffAt ((W.patch _ _ hx).isOpen.mem_nhds hy)
  rw [T.curvature R hz hx hy, ContinuousAlternatingMap.compContinuousLinearMap_apply,
    ← H.projection _ _ hs]
  unfold hessian dir
  rw [← dc_two _ hs]
  congr 1
  ext m
  fin_cases m <;> rfl

end Entries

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
theorem local_square_test
    (ht : let β := (realDiagram S).wedge (b 0).curvature (b 0).curvature
      ∀ j, ∀ᵐ x, SummableAt (dimension_succ hr) V D β j x ∧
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
  apply J.square_of_matrix (hr := hr) ho b t _
    ⟨(T.connection R).curvature, (T.connection R).differential_curvature⟩
    (FibreCharts.square_form S (b 0))
    (congrArg (DirectSum.of _ 1) (t.firstChernQuotient_eq (T.connection R)))
  intro j
  filter_upwards [ht j] with x hx
  refine ⟨hx.1, fun i l => ?_⟩
  rcases hx.2 with ⟨hw, h⟩ | ⟨hz, y, hy, hp, H, h⟩
  · exact (h i l).trans (by rw [hw, zero_mul])
  · exact (h i l).trans (congrArg _ (local_entry R T _ x hz hy hp H i l).symm)

end Relative

end FibreIntegral

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces.Moving
