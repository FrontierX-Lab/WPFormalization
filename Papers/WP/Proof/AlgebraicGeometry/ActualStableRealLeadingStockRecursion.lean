import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockCompare

/-! Reduce length recursion to a single gap census per labelled bordered surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift

def SimpleCensus : Prop :=
  ∀ (g : ℕ) (hg : 2 ≤ g) (x : ℝ) (L : List ℝ), L.length + 1 ≤ 3 * g - 3 →
    ∀ (hx : 0 < x) (hL : ∀ t ∈ L, 0 < t),
      ∃ σ : (surface g hg x hx L hL).Reps, Fixed.SimpleWords
        (surface_positive g hg x hx L hL)
        (surface_dimension g hg x hx L hL) ⟨0, by simp [surface]⟩ σ (tailBoundary g hg x hx L hL)

theorem SimpleCensus.polar (h : SimpleCensus) : PolarSewing :=
  fun g hg x L hl hx hL => ⟨Fixed.Trinion.Stock.compares _,h g hg x L hl hx hL⟩

theorem SimpleCensus.length (h : SimpleCensus) : LengthRecursion := h.polar.length

theorem SimpleCensus.sorted (h : SimpleCensus) (a : PhysicalApproximation) : SortedDVV :=
  h.polar.sorted a

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
