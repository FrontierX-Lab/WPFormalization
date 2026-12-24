import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFullGluing

/-! A trinion survives every extension of the one- or two-neck cut. -/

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
variable {S : Fixed} {r d : ℕ} {w : S.Words} {a : Fin r → PSLAxis S.Source.val}

open WP.V5.Local.Statements
namespace Full

variable (K : Full S)
local notation "Γ" => S.Source.val
variable (l : SL2Lift (Deck S.Source.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
local notation "κ" => prescribedNativeTuple Γ l K.axis
local notation "hκ" => prescribedNativeTuple_simple_disjoint Γ l K.axis K.simple
local notation "hf" => actual_reference_native_finite_area S.Source l
local notation "β" => peripheralCuspClassEquiv Γ l S.P
local notation "J" => MarkedCut.componentEquiv l.group κ (hκ).1 (hκ).2.1 (hκ).2.2 hf β
local notation "N" => CutTree.originalNativeCutDownstairsVertexEquiv Γ l K.axis

open Trinion

variable (U : NeckCut S r w) (ι : Fin r ↪ Fin (pantsDimension S.g S.n))

theorem controlled (h : ∀ i, K.axis (ι i) = U.axis i) (e : Fin r) :
    Trinion.Controlled (S := S) K.axis (if 1 < r ∧ e.val = 0 then U.b else U.b * U.a) :=
  Or.inr ⟨ι e,by rw [h]; exact U.neck e⟩

theorem chamber (h : ∀ i, K.axis (ι i) = U.axis i)
    (i : Fin S.n) (hroot : pslConjugateOrInverse (S.P.generator i) U.a)
    (hb : IsParabolicPSL (U.b : PSL2) ∨ 1 < r) (hr : 0 < r) :
    ∃ v : Vertex Γ K.axis, U.a • v = v ∧ U.b • v = v := by
  apply common K.simple (Or.inl (cusp U.a ⟨i,hroot⟩))
  · rcases hb with h'|h'
    · exact Or.inl h'
    simpa [h'] using K.controlled U ι h ⟨0,hr⟩
  by_cases h' : 1 < r
  · simpa using K.controlled U ι h ⟨1,h'⟩
  simpa [h'] using K.controlled U ι h ⟨0,hr⟩

theorem small (h : ∀ i, K.axis (ι i) = U.axis i)
    (i : Fin S.n) (hroot : pslConjugateOrInverse (S.P.generator i) U.a)
    (hb : IsParabolicPSL (U.b : PSL2) ∨ 1 < r) (hr : 0 < r)
    {b : ℕ} (old : Fin b → Fin S.n) (hi : Injective old) (ht : b + r = 3)
    (hc : ∀ a, old a = i ∨ pslConjugateOrInverse (S.P.generator (old a)) U.b) :
    2 * (U.data l).genus ((U.data l).cuspVertex i) +
      (U.data l).boundaryCount ((U.data l).cuspVertex i) ≤ 3 := by
  obtain ⟨v,ha,hb⟩ := K.chamber U ι h i hroot hb hr
  have hv := K.locate_peripheral l i v U.a hroot ha
  obtain ⟨hg,hn⟩ := K.trivalent l ((K.data l).cuspVertex i)
  suffices Star.Fine (K.data l) i ι old from this.bound (K.gluing l U ι h)
  refine ⟨hi,?_,?_,ht,hg,hn⟩
  · intro a
    rcases hc a with hh|hh
    · rw [hh]
    exact (K.locate_peripheral l (old a) v U.b hh hb).symm.trans hv
  intro e
  let z := if 1 < r ∧ e.val = 0 then U.b else U.b * U.a
  have hz : pslConjugateOrInverse (K.axis (ι e)).deck z := by
    rw [h]
    exact (@pslConjugateOrInverse_equivalence Γ).symm (U.neck e)
  have hu : z • v = v := by
    dsimp [z]
    split
    · exact hb
    rw [mul_smul,ha,hb]
  obtain ⟨s,hs⟩ := K.incident_word l (ι e) v z hz hu
  exact ⟨s,hs.trans hv⟩

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
