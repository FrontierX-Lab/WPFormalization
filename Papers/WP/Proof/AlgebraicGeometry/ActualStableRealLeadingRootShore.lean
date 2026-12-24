import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingNativePeriod

/-! A root pair in the left cut chamber is fixed by every integral neck twist. -/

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
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements

open scoped UpperHalfPlane
variable {S : Fixed}

variable {E : Type} [MeasurableSpace E] {μ : Measure E} {r : ℕ}



open WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicGaps.Normal.BasedPair
variable {w : S.Words}


def OnShore (w : S.Words) (P : S.Decomposition) (i : Fin (pantsDimension S.g S.n)) : Prop :=
  ∃ a b : FN.componentStabilizer (P.axis i) (P.sides i).left, label a.val b.val = w

theorem NativePeriod.belongs {P : S.Decomposition} {i : Fin (pantsDimension S.g S.n)}
    {m : ℤ} {u : S.G} (h : NativePeriod P i m u) (hw : OnShore w P i) :
    u ∈ MulAction.stabilizer S.G w := by
  obtain ⟨f,hf,rfl⟩ := h
  obtain ⟨a,b,rfl⟩ := hw
  rw [map_inv]
  apply Subgroup.inv_mem
  rw [MulAction.mem_stabilizer_iff,smul_label,hf.1 a,hf.1 b]

theorem OnShore.generator {P : S.Decomposition} {i : Fin (pantsDimension S.g S.n)}
    (h : OnShore w P i) (m : ℤ) :
    ∃ u : MulAction.stabilizer S.G w, NativePeriod P i m u.val := by
  obtain ⟨u,hu⟩ := has_native P i m
  exact ⟨⟨u,hu.belongs h⟩,hu⟩

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
