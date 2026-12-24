import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferencePantsExtendSimpleCut
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingTwistOrigin

/-! A simple cut on the original reference determines the cut graph and the chart dimensions. -/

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

structure NeckCut (S : Fixed) (r : ℕ) (w : S.Words) where
  a : Deck S.Source.val
  b : Deck S.Source.val
  names : BasedPair.label a b = w
  axis : Fin r → PSLAxis S.Source.val
  simple : IsSimpleCut S.Source.val axis
  neck : ∀ j : Fin r, pslConjugateOrInverse (if 1 < r ∧ j.val = 0 then b else b * a)
    (axis j).deck

namespace NeckCut

variable {w : S.Words} (K : NeckCut S r w)
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "R" => S.Source
local notation "κ" => prescribedNativeTuple S.Source.val l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint S.Source.val l K.axis K.simple
local notation "hf" => actual_reference_native_finite_area R l
local notation "β" => peripheralCuspClassEquiv S.Source.val l S.P

def data : MulticurveCutData S.n r :=
  cutData l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β

theorem stable (c : Fin (K.data l).components) :
    WP.Stable ((K.data l).genus c) ((K.data l).boundaryCount c) :=
  cut_stable l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β c

theorem euler : (∑ c, (K.data l).genus c) + r + 1 = S.g + (K.data l).components := by
  have hh := cut_euler l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
  have he := actual_reference_geometricGenus R l hf S.P (actualWPPants S.g S.n S.hs)
  rw [← he]
  exact hh

def slot : Fin (pantsDimension S.g S.n) ≃ Fin r ⊕ CutFNChildSlot (K.data l) :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,CutFNChildSlot,Fintype.card_sigma,Fintype.card_fin]
    exact pantsDimension_cut_add _ S.hs (K.stable l) (K.euler l))

end NeckCut

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
