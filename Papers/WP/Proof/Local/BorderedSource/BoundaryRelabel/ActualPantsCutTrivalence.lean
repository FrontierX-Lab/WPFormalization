import Papers.WP.Proof.Local.MarkedReference.ActualReferenceGenus
import Papers.WP.Proof.Topology.ActualMarkedCutGraphConnected
import Papers.WP.Proof.RandomGeometry.CutBoundaryProduct

/-! The actual finite cut of a reference pants system has three labelled
cusp or half-edge slots at every component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology BigOperators

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN WP.V5.Stage1.CorePI1
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open PrimitiveAxisBridge FiniteCut FiniteCut.GlobalFactory FiniteCut.MarkedCut

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {r n : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ i, InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β

/-- The negative Euler characteristic of each pants component and the
global cusp and half-side count identify its exact labelled valence. -/
theorem actual_pants_cut_boundaryCount_eq_three {g : ℕ} (stable : WP.Stable g n)
    (hRank : r = WP.V5.Local.Statements.pantsDimension g n)
    (hCount : Nat.card (Components Δ F) = 2*g+n-2)
    (hTopo : ∀ v : Components Δ F, Nonempty (componentImage Δ F v ≃ₜ PantsInterior)) :
    ∀ a : Fin (D).components, (D).boundaryCount a = 3 ∧ (D).genus a = 0 := by
  let B (a : Fin (D).components) := bordered Δ F hf hS hD ((α).symm a)
  have hEuler (a : Fin (D).components) : 2 * (D).genus a + (D).boundaryCount a = 3 := by
    let v := (α).symm a
    let z := lift Δ F v
    let hz := lift_mem Δ F v
    obtain ⟨e⟩ := hTopo v
    have hP : (B a).negativeEuler = 1 :=
      actual_pants_component_negativeEuler Δ F z hz hf hS hD
        ((finiteCutInteriorAmbientHomeomorph Δ hf F hS hD z hz).trans e)
    have hE := (B a).euler_eq
    change (B a).negativeEuler + 2 = 2 * (B a).genus + (B a).cusps + (B a).boundaries at hE
    have hB : (D).boundaryCount a = (B a).cusps + (B a).boundaries :=
      boundaryCount_eq_model Δ κ hi hs hd hf β a
    change 2 * (B a).genus + (D).boundaryCount a = 3
    omega
  have hBound (a : Fin (D).components) : (D).boundaryCount a ≤ 3 := by
    have h := hEuler a
    omega
  have hCard : (D).components = 2*g+n-2 := by
    have h := Nat.card_congr (componentEquiv Δ κ hi hs hd hf β)
    rwa [Nat.card_fin,hCount,eq_comm] at h
  have hBudget : n + 2*r = 3 * (D).components := by
    unfold WP.V5.Local.Statements.pantsDimension at hRank
    change 2 < 2*g+n at stable
    omega
  have hTotal : (∑ a : Fin (D).components, (D).boundaryCount a) =
      ∑ _a : Fin (D).components, 3 := by
    rw [(D).sum_boundaryCount,hBudget,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.mul_comm]
    simp
  intro a
  have hVal := (Finset.sum_eq_sum_iff_of_le (fun b _ => hBound b)).mp hTotal a (Finset.mem_univ a)
  have hE := hEuler a
  exact ⟨hVal, by omega⟩

#print axioms actual_pants_cut_boundaryCount_eq_three

end WP.V5.Local.MarkedReference
