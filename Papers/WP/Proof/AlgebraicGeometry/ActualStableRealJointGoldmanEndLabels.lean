import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndSigns
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygonBoundary
import Papers.WP.Proof.Geometry.ActualFiniteCutBoundaryCatalog

/-! The routed boundary relation gives an actual signed relation on the deck labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open WP.Topology WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge PhysicalCuspLabels
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "J" => markedIndex Δ F z
local notation "τ" => markedEndDeck Δ F hs hd z hz

theorem labels_balance {g b : ℕ} (r : Fin b)
    (U : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) g b)
    [Fintype (J)] : SignedEnds (τ) := by
  let v := freeArc g b r 0
  have hv : 1 ≤ g ∨ 1 ≤ b := Or.inr (Nat.zero_lt_of_lt r.isLt)
  obtain ⟨L,e,p,s,he⟩ := actual_marked_core_oriented_deck Δ F hs hd z hz hf U hv v
  refine ⟨fun k => s (L.symm k),fun k => (he _).1,?_⟩
  rw [← L.prod_comp]
  have H := congrArg (Abelianization.lift (Abelianization.of.comp e.toMonoidHom))
    (routed_boundary_product hv p)
  simp only [map_prod,Abelianization.lift_apply_of,MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom,map_one] at H
  refine Eq.trans ?_ H
  apply Finset.prod_congr rfl
  intro i _
  simp only [Equiv.symm_apply_apply,(he i).2,map_zpow]

include hf in
theorem empty_labels_balance [Fintype (ParabolicCuspClass Δ)]
    (h : Nonempty (ParabolicCuspClass Δ)) :
    SignedEnds (fun i => (cuspClassPrimitive Δ i).val) := by
  classical
  let x : ℍ := default
  suffices H : ∀ [Fintype (ParabolicCuspClass (pieceGroup Δ ∅ x))],
      Nonempty (ParabolicCuspClass (pieceGroup Δ ∅ x)) →
      SignedEnds (fun i => (cuspClassPrimitive (pieceGroup Δ ∅ x) i).val) by
    rw [pieceGroup_empty] at H
    exact H h
  intro inst hn
  have hx : x ∈ cutOpen Δ ∅ := by simp [cutOpen,upstairsCut,cutTrace]
  have hc := finite_cut_empty_boundary Δ x
  let _ : IsEmpty (ConnectedComponents
      (boundary (pieceGroup Δ ∅ x) (pieceDomain Δ ∅ x))) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨b,_⟩ := ConnectedComponents.surjective_coe y
    exact hc.false b
  let e : markedIndex Δ ∅ x ≃ ParabolicCuspClass (pieceGroup Δ ∅ x) :=
    Equiv.emptySum _ _
  let _ := Fintype.ofEquiv _ e.symm
  obtain ⟨K,m,U,hK,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics
    Δ ∅ x hx hf (by simp) (by simp)
  subst K
  have hm' : 0 < m :=
    hm.symm ▸ Nat.add_pos_right _ (Nat.card_pos (α := ParabolicCuspClass (pieceGroup Δ ∅ x)))
  have hL := labels_balance Δ ∅ (by simp) (by simp) x hx hf ⟨0,hm'⟩ U
  refine signed_along hL e (MonoidHom.id _) ?_
  rintro (v|i)
  · exact isEmptyElim v
  exact .inl (IsConj.refl _)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
