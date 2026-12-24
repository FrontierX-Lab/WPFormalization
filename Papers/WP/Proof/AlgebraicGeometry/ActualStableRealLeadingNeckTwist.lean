import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCuffCovariance

/-! A gap stabilizer preserves every oriented neck and commutes with its real twist. -/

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

open WP.External.HyperbolicPacking WP.V5.Local.BorderedSource WP.V5.Stage1.DisjointCarriers

open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open BasedPair

open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

namespace NeckWords

variable {w : S.Words} (K : NeckWords S r w)
local notation "H" => MulAction.stabilizer S.G w

theorem oriented (u : H) : ∃ f : S.M.geometricAut, mappingClassOf S.P S.M f⁻¹ = u.val ∧
    ∀ j, ∃ d, f.val (cutAxis K.pants K.D K.slot j) =
      d * cutAxis K.pants K.D K.slot j * d⁻¹ := by
  have hw : u.val⁻¹ • BasedPair.label K.a K.b = BasedPair.label K.a K.b := by
    rw [K.names]
    exact MulAction.mem_stabilizer_iff.mp ((H).inv_mem u.property)
  obtain ⟨f,hf,h₁,h₂⟩ := OrderTrace.lift_pair S.M hw
  refine ⟨f,by rw [map_inv,hf,inv_inv],fun j => ?_⟩
  let a := if 1 < r ∧ j.val = 0 then K.b else K.b * K.a
  have ha : f.val a = a := by simp only [a,apply_ite f.val,map_mul,h₁,h₂]
  obtain ⟨c,h|h⟩ : pslConjugateOrInverse a (cutAxis K.pants K.D K.slot j) := K.neck j
  · exact ⟨f.val c * c⁻¹,by rw [h,map_mul,map_mul,map_inv,ha]; group⟩
  exact ⟨f.val c * c⁻¹,by rw [h,map_mul,map_mul,map_inv,map_inv,ha]; group⟩

theorem covariant (F : BorderedWP.ClassicalFNCoordinates K.pants S.L)
    (u : H) (j : Fin r) (x : S.X) (t : ℝ) :
    F.chart (u • F.chart.symm (borderedFNTwistCoordinate (K.slot.symm (.inl j))
      (F.chart x) t)) = borderedFNTwistCoordinate (K.slot.symm (.inl j)) (F.chart (u • x)) t := by
  obtain ⟨f,hf,Hf⟩ := K.oriented u
  obtain ⟨d,hd⟩ := Hf j
  have h := fixed_oriented_marking_commutes_physical_twist K.pants (.ofClassical F) S.M
    S.act (K.slot.symm (.inl j)) f d hd x t
  rw [hf] at h
  exact h

end NeckWords

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
