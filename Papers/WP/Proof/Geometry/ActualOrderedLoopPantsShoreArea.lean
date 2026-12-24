import Papers.WP.Proof.Geometry.ActualOnePantsCyclicArcs
import Papers.WP.Proof.Topology.ActualMarkedCutFiberStability

/-! The actual ordered reference loop has both original signs on the
same native pair of pants, and that piece has canonical area (2π). -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

open PrimitiveAxisBridge ConvexDomain GlobalFactory WP.Geometry.HyperbolicCusps
open WP.External.HyperbolicPacking WP.Topology

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  {r n : ℕ} (κ : Fin r → Classes.Primitive Δ) (hi : Function.Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
    (Ico 0 (Classes.length Δ (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
  (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)

local notation "F" => orderedCut Δ κ
local notation "hS" => orderedCut_simple Δ κ hs
local notation "hD" => orderedCut_disjoint Δ κ hd
local notation "D" => cutData Δ κ hi hs hd hf β
local notation "α" => componentIndex Δ F hf hS hD
local notation "π" => OrbitSurface.projection Δ

/-- The ordered vertex label exactly records the native original signed
boundary component for either sign. -/
theorem actual_ordered_edge_signed_factory_vertex (e : Fin r) (b : Bool) :
    ((globalSideEquiv Δ F hS hD).symm ((orderedCutEquiv Δ κ hi) e,b)).1 =
      (α).symm ((D).edgeVertex (e,finTwoEquiv.symm b)) := by
  change _ = (α).symm ((α) (sideVertex Δ κ hi hs hd (e,finTwoEquiv.symm b)))
  rw [Equiv.symm_apply_apply]
  unfold sideVertex markedSideEquiv
  rw [Equiv.symm_trans_apply]
  congr 1
  simp only [Equiv.prodCongr_symm,Equiv.symm_symm,Equiv.prodCongr_apply,Prod.map_apply,
    Equiv.apply_symm_apply]

/-- The original side map and the native Gauss--Bonnet identity
instantiate the geometric opposite-shore theorem directly for the old
ordered loop cuff, without extra hypotheses about its boundary labels. -/
theorem actual_ordered_loop_pants_shore_and_area (e : Fin r)
    (hLoop : (D).edgeVertex (e, 0) = (D).edgeVertex (e, 1))
    (hPants : (D).genus ((D).edgeVertex (e, 0)) = 0 ∧
      (D).boundaryCount ((D).edgeVertex (e, 0)) = 3) :
    let w := (α).symm ((D).edgeVertex (e, 0))
    let z := lift Δ F w
    let K := pieceGroup Δ F z
    let C := pieceDomain Δ F z
    (∀ b : Bool, ((globalSideEquiv Δ F hS hD).symm ((orderedCutEquiv Δ κ hi) e,b)).1 =
      factoryVertex Δ F z (lift_mem Δ F w)) ∧
    OrbitSurface.area K (imageDomain K C) ≠ ⊤ ∧
    canonicalArea K C univ = ENNReal.ofReal (2 * Real.pi) := by
  let i := (D).edgeVertex (e, 0)
  let w := (α).symm i
  let z := lift Δ F w
  have hz := lift_mem Δ F w
  let B := bordered Δ F hf hS hD w
  have hGen : B.genus = 0 := hPants.1
  have hEnds : B.cusps + B.boundaries = 3 :=
    (boundaryCount_eq_model Δ κ hi hs hd hf β i).symm.trans hPants.2
  have hEuler := B.euler_eq
  change B.negativeEuler + 2 = 2 * B.genus + B.cusps + B.boundaries at hEuler
  have he : B.negativeEuler = 1 := by omega
  refine ⟨?_,pieceDomain_finite_area Δ hf F z hz,?_⟩
  · intro b
    rw [actual_ordered_edge_signed_factory_vertex Δ κ hi hs hd hf β e b]
    rw [show factoryVertex Δ F z hz = w from lift_component Δ F w]
    cases b
    · rfl
    · exact congrArg (α).symm hLoop.symm
  · change B.surface.area univ = _
    rw [B.gauss_bonnet,he]
    simp

end WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
