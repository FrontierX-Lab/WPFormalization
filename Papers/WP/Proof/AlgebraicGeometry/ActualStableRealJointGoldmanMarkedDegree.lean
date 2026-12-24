import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPolygonDegree
import Papers.WP.Proof.Topology.ActualMarkedCoreOrientedDeck
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

/-! Detect two arbitrary marked ends by periods on the actual compact core. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.Topology WP.Topology.CanonicalOrientableBoundary
open LeanEval.Topology.ClassificationOfSurfaces

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open PrimitiveAxisBridge PhysicalCuspLabels Set
open scoped UpperHalfPlane MatrixGroups

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "J" => markedIndex Δ F z
local notation "deck" => markedEndDeck Δ F hs hd z hz

theorem marked_degree_pair {g b : ℕ} (r : Fin b)
    (U : StandardOrientable.PairModel (finiteCutCompactCore Δ F z hz)
      (markedCoreBoundary Δ F hs hd z hz hf) g b)
    [DecidableEq (J)] (t i : J) :
    ∃ χ : D → ℝ, (∀ a c, χ (a * c) = χ a + χ c) ∧ ∀ k : J,
      |χ (deck k)| = |(if t = k then 1 else 0) - (if i = k then 1 else 0)| := by
  classical
  have hv : 1 ≤ g ∨ 1 ≤ b := Or.inr (Nat.zero_lt_of_lt r.isLt)
  obtain ⟨L,e,p,ε,he⟩ :=
    actual_marked_core_oriented_deck Δ F hs hd z hz hf U hv (freeArc g b r 0)
  obtain ⟨f,hf',ha⟩ := routed_degree_pair g b (L.symm t) (L.symm i) r hv p
  let χ (a : D) := f (e.symm a)
  have hχ (a c : D) : χ (a * c) = χ a + χ c := by unfold χ; rw [map_mul, hf']
  refine ⟨χ,hχ,fun k => ?_⟩
  obtain ⟨j,rfl⟩ := L.surjective k
  have h₁ : χ (deck (L j) ^ ε j) =
      (if t = L j then 1 else 0) - (if i = L j then 1 else 0) := by
    unfold χ
    rw [← (he j).2, e.symm_apply_apply, ha]
    simp only [L.symm_apply_eq]
  rw [← h₁]
  rcases Int.isUnit_iff.mp (he j).1 with h|h
  · rw [h,zpow_one]
  rw [h,zpow_neg_one]
  have h₀ := hχ 1 1
  rw [one_mul] at h₀
  have hx := hχ (deck (L j)) (deck (L j))⁻¹
  rw [mul_inv_cancel] at hx
  rw [show χ (deck (L j))⁻¹ = -χ (deck (L j)) by linarith, abs_neg]

include hs hd hz hf in
theorem marked_cusp_pair [DecidableEq (ParabolicCuspClass (D))]
    (t i : ParabolicCuspClass (D)) :
    ∃ χ : D → ℝ, (∀ a c, χ (a * c) = χ a + χ c) ∧ ∀ k : ParabolicCuspClass (D),
      |χ (cuspClassPrimitive (D) k).val| =
        |(if t = k then 1 else 0) - (if i = k then 1 else 0)| := by
  classical
  obtain ⟨B,m,U,hB,_,hm,_⟩ := OriginalBD.borderedGeometry_genus_semantics Δ F z hz hf hs hd
  subst B
  let := finite_finiteCutCuspClasses Δ F z hz hf
  have : Nonempty (ParabolicCuspClass (D)) := ⟨t⟩
  have hm' : 0 < m :=
    hm.symm ▸ Nat.add_pos_right _ (Nat.card_pos (α := ParabolicCuspClass (D)))
  obtain ⟨χ,hχ,he⟩ := marked_degree_pair Δ F hs hd z hz hf ⟨0,hm'⟩ U (.inr t) (.inr i)
  refine ⟨χ,hχ,fun k => ?_⟩
  change |χ (deck (.inr k))| = _
  rw [he]
  simp only [markedIndex, Sum.inr.injEq]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
