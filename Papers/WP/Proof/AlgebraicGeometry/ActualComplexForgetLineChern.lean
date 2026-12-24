import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetLine

/-! The first Chern class and the squared metric descend through the arrow restrictions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

open Collision

namespace LocalMap
variable {I J A B : Type}
    {C : OpenSmoothChartArrows I A (RealModel e)}
    {D : OpenSmoothChartArrows J B (RealModel d)}
    {L : LocalMap C D} {M : OpenComplexLineFrames D}
    (h : L.Matches M)

def Matches.weight (w : Weight M) : Weight h.line where
  value i x := w.value (L.onIndex i) (L.onChart i x)
  smooth i := (w.smooth _).comp (L.smooth i) (L.mapsChart i)
  positive i x hx := w.positive _ _ (L.mapsChart i hx)
  compatible a x hx := by
    have hm := (L.germ a ⟨x,hx⟩).self_of_nhds
    have hw := w.compatible _ _ hm.1
    change _ = ‖L.transition M a x‖ ^ 2 * _
    rw [L.transition_at M _ hx]
    rw [L.source,L.target,hm.2.1] at hw
    exact hw

set_option synthInstance.maxHeartbeats 150000 in
-- Compare the degree-one summands on both chart presentations.
set_option maxHeartbeats 1600000 in
-- The pullback of the quotient Chern representative gives the same class on the refinement.
theorem Matches.chern (c : OpenComplexLineConnection D M) :
    (h.connection c).inEvenRing = L.pull c.inEvenRing := by
  apply L.ring_bijective.1
  rw [L.pull_apply]
  unfold OpenComplexLineConnection.inEvenRing
  rw [L.restrict.evenRingPullback_of,L.forget.evenRingPullback_of,h.quotient]

end LocalMap

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
