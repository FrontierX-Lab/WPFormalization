import Papers.WP.Proof.Topology.ActualFiniteCutOriginalMarkedData

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology BigOperators
open Set Metric _root_.Topology

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain GlobalFactory IntrinsicBoundary
open WP.External WP.External.ShortFillingGeometry WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {k n : ℕ} (κ : Fin k → Classes.Primitive Δ) (hi : Function.Injective κ)
variable (hs : ∀ e, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
  (Ico 0 (Classes.length Δ (κ e))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "α" => componentIndex Δ F hf hS hD
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "B" a:max => bordered Δ F hf hS hD (Equiv.symm α a)

/-- Both original boundary-label fibers are retained, including both sides of a loop. -/
def boundaryLabelEquiv (a : Fin (D).components) :
    Fin (B a).cusps ⊕ Fin (B a).boundaries ≃ (D).Boundary a :=
  Equiv.sumCongr (cuspEquiv Δ κ hi hs hd hf β a) (halfSideEquiv Δ κ hi hs hd hf β a)

theorem boundaryCount_eq_model (a : Fin (D).components) :
    (D).boundaryCount a = (B a).cusps + (B a).boundaries := by
  have h := Fintype.card_congr (boundaryLabelEquiv Δ κ hi hs hd hf β a)
  change Fintype.card ((D).Boundary a) = _
  simpa only [Fintype.card_sum, Fintype.card_fin] using h.symm

theorem cut_stable (a : Fin (D).components) : WP.Stable ((D).genus a) ((D).boundaryCount a) := by
  rw [boundaryCount_eq_model]
  have he := (B a).euler_eq
  have hn : 0 < (B a).negativeEuler :=
    CWCount.original_negativeEuler_pos Δ F (GlobalFactory.lift Δ F ((α).symm a))
      (lift_mem Δ F ((α).symm a)) hf hS hD
  change 2 < 2 * (B a).genus + ((B a).cusps + (B a).boundaries)
  omega

def allCuspLabelsEquiv : (Σ a : Fin (D).components, Fin (B a).cusps) ≃ Fin n :=
  (Equiv.sigmaCongrRight (cuspEquiv Δ κ hi hs hd hf β)).trans
    (Equiv.sigmaFiberEquiv (D).cuspVertex)

def allHalfSideLabelsEquiv :
    (Σ a : Fin (D).components, Fin (B a).boundaries) ≃ Fin k × Fin 2 :=
  (Equiv.sigmaCongrRight (halfSideEquiv Δ κ hi hs hd hf β)).trans
    (Equiv.sigmaFiberEquiv (D).edgeVertex)

theorem sum_model_cusps : (∑ a : Fin (D).components, (B a).cusps) = n := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using
    Fintype.card_congr (allCuspLabelsEquiv Δ κ hi hs hd hf β)

theorem sum_model_boundaries : (∑ a : Fin (D).components, (B a).boundaries) = 2 * k := by
  simpa only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_prod, Nat.mul_comm] using
    Fintype.card_congr (allHalfSideLabelsEquiv Δ κ hi hs hd hf β)

include β in
theorem ambient_cusps_eq : (CompleteFiniteType.completeBorderedGeometry Δ hf).cusps = n := by
  change Nat.card (ParabolicCuspClass Δ) = n
  calc
    _ = Nat.card (Fin n) := (Nat.card_congr β).symm
    _ = n := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
