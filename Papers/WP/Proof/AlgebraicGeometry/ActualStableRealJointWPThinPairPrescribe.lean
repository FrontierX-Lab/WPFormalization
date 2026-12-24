import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinPairRemove

/-! Prescribe every cusp in the short-pair list before the first cut. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

open Set Function
open scoped UpperHalfPlane MatrixGroups
open Leading Leading.Fixed Leading.Fixed.Trinion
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

open Graft Physical.Surgery WP.V5.Local.BasedCarrier
open scoped ENNReal
namespace PairList

variable {S : Fixed}
local notation "Γ" => S.Source.val

attribute [local instance] Graft.disc Graft.free

local notation "ℓ" => classicalLift (Deck S.Source.val) S.Source.val.property.2
variable {w : S.Words} (K : NeckCut S 1 w) (P : Enumeration K.extend.D 1)
    (M : Graft.Placement K P)
local notation "T₀" => retained K P


variable {q : List ℝ}

set_option maxHeartbeats 950000 in
-- Profile changes force reduction of both child and ambient marking actions.
theorem prescribe_tail {r : ℝ} (A : Pairs S (r :: q).length)
    (h : Ends S (A (0, false)).val (A (0, true)).val w)
    (hc : P.index P.root = K.extend.D.cuspVertex (A (0, false)).val)
    (hg : 3 ≤ S.g) (ht : Small q) (hl : r ≤ 1 / 2)
    (hc' : Fintype.card (Bool ⊕ Cusp (T₀)) = Fintype.card (Cusp S)) :
    ∃ B : Pairs (T₀) q.length, ∀ D, Recognizes (T₀) q D B →
      Recognizes S (r :: q) (graft w r (link K P M) D) A := by
  obtain ⟨u,hu,h₀⟩ := selected K P M h hc
  have hn : A (0, true) ≠ A (0, false) := A.injective.ne (by simp)
  obtain ⟨B,he⟩ := remove (n := q.length) A hn u hu hc'
  refine ⟨B,fun D hD U y => ?_⟩
  have hu' (U : Profile S) (y : U.surface.X) (hy : sees U y w ∈ Ioo 0 (1 / 2)) :
      (fun t => sees U y (link K P M t)) ∈ D ↔ All S q (B.trans u) (sees U y) := by
    obtain ⟨V,z,hz⟩ := read_child K P M U y hy.1
    have hx : sees V z = fun t => sees U y (link K P M t) := hz
    refine (show _ ↔ All (T₀) q B (fun t => sees U y (link K P M t)) from
      hx ▸ hD V z).trans ?_
    apply forall_congr'
    intro k
    have hb : B (k,true) ≠ B (k,false) := B.injective.ne (by simp)
    exact (h₀ U y hg hy _ _ hb _ (ht _ (List.get_mem q k)).2).symm
  rw [← he,all_add]
  have hf := first_orbit (change_ends U h) hg hl y
  have ht' (g : U.surface.G) (hw : sees U y (g • w) ∈ Ioo 0 r) :
      (fun t => sees U y (g • link K P M t)) ∈ D ↔ All S q (B.trans u) (sees U y) := by
    have hz : sees U (turn U.surface g⁻¹ y) w ∈ Ioo 0 (1 / 2) := by
      rw [sees_move]
      exact ⟨hw.1,hw.2.trans_le hl⟩
    have h₁ := (hu' U _ hz).trans (all_move ht (B.trans u) U y g⁻¹)
    simp_rw [sees_move] at h₁
    exact h₁
  constructor
  · rintro ⟨g,hg',hd'⟩
    exact ⟨hf.mpr ⟨g,hg'⟩,(ht' g hg').mp hd'⟩
  rintro ⟨h₁,h₂⟩
  obtain ⟨g,hg'⟩ := hf.mp h₁
  exact ⟨g,hg',(ht' g hg').mpr h₂⟩

end PairList

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
