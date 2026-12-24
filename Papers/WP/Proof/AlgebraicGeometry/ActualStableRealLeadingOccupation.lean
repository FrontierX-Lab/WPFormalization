import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedRecursion
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalMarkedIdentity

/-! A cut label has a measured stabilizer chart or an unstable complementary component. -/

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
namespace Fixed

variable {E : Type} [MeasurableSpace E] {S : Fixed} {μ : Measure E} {D : E → Description}

inductive Occupation (S : Fixed) (μ : Measure E) (D : E → Description) where
  | chart (A : Cut S μ D)
  | empty (h : ∀ t, ∃ a ∈ (D t).children, ¬ WP.Stable a.1 a.2.length)

namespace Occupation

def Index : Occupation S μ D → Type
  | .chart A => S.G ⧸ A.H
  | .empty _ => Empty

def read : (A : Occupation S μ D) → A.Index → S.X → E
  | .chart A => fun c y => A.read (c.out⁻¹ • y)
  | .empty _ => fun e => Empty.elim e

def series (A : Occupation S μ D) (q : E → ℝ≥0∞) (y : S.X) :=
  ∑' j : A.Index, q (A.read j y)

theorem presented (A : Occupation S μ D) (q : E → ℝ≥0∞) :
    Presented S μ D q (A.series q) := by
  cases A with
  | chart A => exact Or.inl ⟨A, rfl⟩
  | empty h =>
    refine Or.inr ⟨funext fun _ => ?_, h⟩
    let _ : IsEmpty (Index (.empty h : Occupation S μ D)) := inferInstanceAs (IsEmpty Empty)
    exact tsum_empty

end Occupation

structure Cuts (S : Fixed) (g : ℕ) (L : List ℝ) where
  A : (j : ↥(Finset.range L.length)) → Occupation S ray (exterior g j.val L)
  B : Occupation S quadrant (nonseparating g L)
  C : (k : ↥(Finset.range (g + 1))) → (I : ↥(Finset.range L.length).powerset) →
    Occupation S quadrant (separating g k.val (fun i => decide (i ∈ I.val)) L)

end Fixed

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
