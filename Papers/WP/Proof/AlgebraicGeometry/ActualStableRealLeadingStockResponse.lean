import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingStockPack

/-! A physical twist changes exactly its associated child coordinate. -/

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

open BorderedWP (toMarkedClass)
open MeasureTheory
variable {S Z : Fixed}
local notation "X" => PositiveFNDomain S.g S.n
local notation "J" => Fin (pantsDimension S.g S.n)
local notation "Y" => PositiveFNDomain Z.g Z.n
local notation "I" => Fin (pantsDimension Z.g Z.n)
local notation "T" => actualWPPants Z.g Z.n Z.hs

structure Response (S Z : Fixed) (D : S.Decomposition)
    (slot : Fin (pantsDimension Z.g Z.n) → Fin (pantsDimension S.g S.n))
    (f : Deck Z.Source.val →* Deck S.Source.val) : Prop where
  inj : Injective slot
  word : ∀ j, (D.axis (slot j)).deck = f ((actualWPPants Z.g Z.n Z.hs).axis j).deck
  own : ∀ j, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
    ∀ (ρ τ : S.Reps) (u v : Z.Reps),
      u.val = restrictMarkedHolonomy f ρ.val → v.val = restrictMarkedHolonomy f τ.val →
      ∀ t, BorderedWP.PhysicalTwistRelation D (slot j) ρ τ t →
        Z.F.chart (toMarkedClass v) =
          borderedFNTwistCoordinate j (Z.F.chart (toMarkedClass u)) (ε*t)
  quiet : ∀ i, i ∉ range slot → ∀ (ρ τ : S.Reps) (u v : Z.Reps),
    u.val = restrictMarkedHolonomy f ρ.val → v.val = restrictMarkedHolonomy f τ.val →
    ∀ t, BorderedWP.PhysicalTwistRelation D i ρ τ t → toMarkedClass u = toMarkedClass v

variable {D : S.Decomposition} {slot : Fin (pantsDimension Z.g Z.n) →
    Fin (pantsDimension S.g S.n)} {f : Deck Z.Source.val →* Deck S.Source.val}

theorem Response.step (U : Response S Z D slot f) (j : I) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ (ρ τ : S.Reps) (u v : Z.Reps),
      u.val = restrictMarkedHolonomy f ρ.val → v.val = restrictMarkedHolonomy f τ.val →
      ∀ i t, BorderedWP.PhysicalTwistRelation D i ρ τ t →
        (Z.F.chart (toMarkedClass v)).val.2 j =
          (Z.F.chart (toMarkedClass u)).val.2 j + if i = slot j then ε*t else 0 := by
  obtain ⟨ε,hε,h⟩ := U.own j
  refine ⟨ε,hε,?_⟩
  intro ρ τ u v hu hv i t ht
  by_cases he : i = slot j
  · subst i
    rw [h ρ τ u v hu hv t ht]
    simp [borderedFNTwistCoordinate]
  rw [ite_eq_right he,add_zero]
  by_cases hi : i ∈ range slot
  · obtain ⟨k,rfl⟩ := hi
    obtain ⟨δ,_,hk⟩ := U.own k
    rw [hk ρ τ u v hu hv t ht]
    have hne : j ≠ k := fun e => he (congrArg slot e.symm)
    simp [borderedFNTwistCoordinate,hne]
  rw [U.quiet i hi ρ τ u v hu hv t ht]

end Trinion.Stock
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
