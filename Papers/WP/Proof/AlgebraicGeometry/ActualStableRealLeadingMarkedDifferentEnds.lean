import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuspLift
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingMarkedCuspParity

/-! An interior cuff and its continuation past a cusp are different simple classes. -/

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


set_option maxHeartbeats 920000 in
-- Move the two incident words to the same marked three-ended component.
include l in
theorem different (hr : 1 < pantsDimension S.g S.n ∨ 1 < S.n)
    (i : Fin S.n) (e : Fin (pantsDimension S.g S.n)) {x y : Deck Γ}
    (hx : pslConjugateOrInverse (S.P.generator i) x)
    (hy : pslConjugateOrInverse (K.axis e).deck y) :
    ¬ pslConjugateOrInverse y (y * x) := by
  intro h
  have eq := @pslConjugateOrInverse_equivalence Γ
  obtain ⟨v,ha,hb⟩ := common (S := S) (x := x) (y := y) K.simple
    (Or.inl (cusp x ⟨i,hx⟩))
    (Or.inr ⟨e,eq.symm hy⟩) (Or.inr ⟨e,eq.symm (eq.trans hy h)⟩)
  let c := (K.data l).cuspVertex i
  let w₀ := anchor l K c
  obtain ⟨B,hB⟩ := anchored_basis l K i
  obtain ⟨d,hd⟩ := anchor_orbit l K c v (K.locate_peripheral l i v x hx ha)
  have hm (z : Deck Γ) (hz : z • v = v) : ∃ u : FreeGroup Bool, (B u).val = d * z * d⁻¹ := by
    have hs : d * z * d⁻¹ ∈ CutTree.componentStabilizer Γ K.axis w₀ := by
      apply (mem_componentStabilizer_iff Γ K.axis w₀ _).mpr
      change d • v = w₀ at hd
      change (d * z * d⁻¹) • w₀ = w₀
      rw [← hd,mul_smul,inv_smul_smul,mul_smul,hz]
    obtain ⟨u,hu⟩ := B.surjective ⟨_,hs⟩
    exact ⟨u,congrArg Subtype.val hu⟩
  obtain ⟨a,he⟩ := hm x ha
  obtain ⟨b,hf'⟩ := hm y hb
  have he' : pslConjugateOrInverse x (B a).val := ⟨d,Or.inl he⟩
  have hq : pslConjugateOrInverse y (B b).val := ⟨d,Or.inl hf'⟩
  have ht : pslConjugateOrInverse (y * x) (B (b * a)).val := by
    refine ⟨d,Or.inl ?_⟩
    rw [map_mul,Subgroup.coe_mul,he,hf']
    group
  have hb' := K.axial_unique l hr w₀ (i := i) (anchor_label l K c) e (eq.trans hy hq)
    ((mem_componentStabilizer_iff Γ K.axis w₀ _).mp (B b).property)
  refine K.parity B (eq.trans (eq.symm hB) (eq.trans hx he')) ?_
    (eq.trans (eq.symm hq) (eq.trans h ht)) hb'
  have hp := cusp (B (FreeGroup.of true)).val ⟨i,hB⟩
  obtain ⟨_,_,hu⟩ := parabolic_fixes_unique_native_component Γ K.axis K.simple _ hp
  have hu' := (mem_componentStabilizer_iff Γ K.axis w₀ _).mp (B (FreeGroup.of true)).property
  exact fun g hg => (hu _ hg).trans (hu _ hu').symm

end Full
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed
