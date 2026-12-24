import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockOffset

/-! Read one child twist coordinate up to its measurable length-dependent origin. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed

open WP.V5.GenuineChildCut WP.V5.CutComponentFamily WP.V5.Local.CutTree
open WP WP.External WP.External.HyperbolicPacking WP.V5.Stage1.DisjointCarriers
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.BorderedSource WP.V5.Local.WPSource WP.V5.Local.MarkedReference
open WP.V5.Local.CuspLabels WP.V5.ReindexedCut WP.V5.ActualCutFibre WP.V5.BoundaryRelabelProposal
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut MarkedCut GlobalFactory
open ConvexDomain PhysicalCuspLabels
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.CompleteFiniteType
open WP.Geometry.HyperbolicGaussBonnet
open WP.Topology.StandardOrientable

open WP.Geometry.HyperbolicGaps.Normal.BasedPair

open WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.Local.Statements
namespace Trinion.Stock
open MeasureTheory
variable {S : Fixed} {g n : ℕ}
local notation "X" => PositiveFNDomain S.g S.n
local notation "J" => Fin (pantsDimension S.g S.n)
local notation "Y" => PositiveFNDomain g n
local notation "I" => Fin (pantsDimension g n)

structure Law (S : Fixed) (s : Set (PositiveFNDomain S.g S.n)) (g n : ℕ)
    (slot : Fin (pantsDimension g n) → Fin (pantsDimension S.g S.n)) where
  chart : s → PositiveFNDomain g n
  measurable : Measurable chart
  length : ∀ p i, (chart p).val.1 i = p.val.val.1 (slot i)
  motion : ∀ j, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ (p q : s) i t, q.val = borderedFNTwistCoordinate i p.val t →
      (chart q).val.2 j = (chart p).val.2 j + if i = slot j then ε*t else 0

variable {s : Set (PositiveFNDomain S.g S.n)}
  {slot : Fin (pantsDimension g n) → Fin (pantsDimension S.g S.n)}

theorem affine (A : Law S s g n slot)
    (hs : MeasurableSet s) (sat : ∀ p ∈ s, ∀ q : X, p.val.1 = q.val.1 → q ∈ s)
    (j : I) : ∃ (ε : ℝ) (b : (J → ℝ) → ℝ),
      (ε = 1 ∨ ε = -1) ∧ Measurable b ∧
      ∀ p : s, (A.chart p).val.2 j = b p.val.val.1 + ε * p.val.val.2 (slot j) := by
  obtain ⟨ε,hε,hm⟩ := A.motion j
  let u (p : s) := (A.chart p).val.2 j - ε * p.val.val.2 (slot j)
  have hu : Measurable u :=
    ((measurable_pi_apply j).comp (measurable_snd.comp
      (measurable_subtype_coe.comp A.measurable))).sub
      (measurable_const.mul ((measurable_pi_apply (slot j)).comp
        (measurable_snd.comp (measurable_subtype_coe.comp measurable_subtype_coe))))
  have hInv (p : X) (hp : p ∈ s) (i : J) (t : ℝ) :
      u ⟨borderedFNTwistCoordinate i p t,sat p hp _ rfl⟩ = u ⟨p,hp⟩ := by
    let p' : s := ⟨p,hp⟩
    let q : s := ⟨borderedFNTwistCoordinate i p t,sat p hp _ rfl⟩
    change (A.chart q).val.2 j - ε * q.val.val.2 (slot j) = u p'
    rw [hm p' q i t rfl]
    by_cases h : i = slot j
    · simp [h,q,u,p',borderedFNTwistCoordinate,mul_add]
    simp [h,Ne.symm h,q,u,p',borderedFNTwistCoordinate]
  obtain ⟨b,hb,h⟩ := zero_section s hs sat u hu hInv
  exact ⟨ε,b,hε,hb,fun p => (sub_eq_iff_eq_add.mp (h p).symm)⟩

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
