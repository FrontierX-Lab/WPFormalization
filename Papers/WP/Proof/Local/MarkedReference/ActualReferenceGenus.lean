import Papers.WP.Proof.Local.MarkedReference.ActualPantsComponentEuler
import Papers.WP.Proof.Topology.ActualMarkedCutAreaEuler

/-! The actual reference surface genus is recovered from the Euler
characteristics of its own genuine pants components. -/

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
variable (hs : ∀ i, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β

include hi hs hd β in
/-- On the original cofinite reference, the exact count of genuine
pants components determines the actual geometric genus. -/
theorem actual_reference_genus_of_pants_components {g : ℕ} (stable : WP.Stable g n)
    (hCount : Nat.card (Components Δ F) = 2*g+n-2)
    (hTopo : ∀ v : Components Δ F, Nonempty (componentImage Δ F v ≃ₜ PantsInterior)) :
    CompleteFiniteType.geometricGenus Δ hf = g := by
  let S := CompleteFiniteType.completeBorderedGeometry Δ hf
  let B (a : Fin (D).components) := bordered Δ F hf hS hD (Equiv.symm α a)
  have hP (a : Fin (D).components) : (B a).negativeEuler = 1 := by
    let v := (α).symm a
    let z := lift Δ F v
    let hz := lift_mem Δ F v
    obtain ⟨e⟩ := hTopo v
    exact actual_pants_component_negativeEuler Δ F z hz hf hS hD
      ((finiteCutInteriorAmbientHomeomorph Δ hf F hS hD z hz).trans e)
  have hE := sum_negativeEuler Δ κ hi hs hd hf β
  change (∑ a : Fin (D).components, (B a).negativeEuler) = S.negativeEuler at hE
  simp only [hP, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hE
  have hCard : (D).components = 2*g+n-2 := by
    have h := Nat.card_congr (componentEquiv Δ κ hi hs hd hf β)
    rwa [Nat.card_fin,hCount,eq_comm] at h
  have hN : S.negativeEuler = 2*g+n-2 := hE.symm.trans hCard
  have hEuler := S.euler_eq
  change S.negativeEuler + 2 = 2 * S.genus + S.cusps + S.boundaries at hEuler
  rw [hN,ambient_cusps_eq Δ hf β, CompleteFiniteType.completeBorderedGeometry_boundaries_zero] at hEuler
  change 2 < 2*g+n at stable
  change S.genus = g
  omega

end WP.V5.Local.MarkedReference
