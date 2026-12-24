import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalDeepCuspArea
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCutFrickeRoot

/-! The actual area omitted in the original physical planar cap by the
unit-horocycle depth cut of (X.1). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Classical UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WordGraphBorel
open WP.V5.Stage1.LiteralCutTransplant WP.V5.Stage1.NativeQuotient WP.V5.ActualCutFibre
open WP.V5.Local.ConformalWitness.FiniteCuspCap WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut

/-- A true finite cap with k=j+2 original cusps loses at most k exp(-t)
ambient area on its very same open side at depth t. -/
theorem actual_original_planar_cap_depth_area_le (p : WaistSideRoot)
    (l : SL2Lift (Deck p.val.1.1)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (hp : IsPrimitiveIn p.val.1.1.val.group p.val.1.2)
    (hs : hasSimpleWaistTrace p.val.1.1 p.val.1.2) (hf : OrbitSurface.area l.group univ ≠ ⊤)
    (j : ℕ)
    (hArea : waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 =
      ENNReal.ofReal (2 * Real.pi * ((j : ℝ) + 1)))
    (hC : hasAtLeastCuspClasses (waistSideGroup p) (j+2) ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (j+3))
    (t : ℝ) (ht : Real.arsinh (Real.exp (-t) / 2) ≤ 1 / 4) :
    area p.val.1.1 (projection p.val.1.1 '' {x ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) x t}) ≤
      ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)) := by
  let Γ := p.val.1.1
  let F := rootedOriginalCut p l hp
  let z := p.val.2
  let K := cutSurface Γ l F z
  let lK := cutLift Γ l F z
  let a := rootedOriginalPrimitive p hp
  have hK : K = waistSideGroup p := by
    change cutSurface Γ l {nativeAxialClass Γ l a} z = _
    exact actual_singleton_cutSurface_eq_waistSide p l _ (nativeAxialClass_trace Γ l a)
  have hLift : lK.group = pieceGroup l.group F z := cutLift_group Γ l F z
  have hFin := finite_finiteCutCuspClasses l.group F z (rootedOriginalCut_mem_open p l hp) hf
  let : Finite (ParabolicCuspClass lK.group) := hLift.symm ▸ hFin
  have hCard := (rootedOriginalCut_planar_of_area_and_cusps p l hp hs hf j hArea hC).2.1
  change Nat.card (ParabolicCuspClass (pieceGroup l.group F z)) = j+2 at hCard
  have hCardK : Nat.card (ParabolicCuspClass lK.group) = j+2 := hLift.symm ▸ hCard
  have bound (Q : SurfaceGroup) (hQ : Q = waistSideGroup p) (lQ : SL2Lift (Deck Q))
      (β : Fin (j+2) ≃ ParabolicCuspClass lQ.group) :
      area p.val.1.1 (projection p.val.1.1 '' {x ∈ waistLiftSide p | groupDeepCusp (waistSideGroup p) x t}) ≤
        ENNReal.ofReal (((j : ℝ) + 2) * Real.exp (-t)) := by
    subst Q
    simpa only [Nat.cast_add,Nat.cast_ofNat] using original_waist_deep_cusp_area_le p l lQ β t ht
  exact bound K hK lK (Finite.equivFinOfCardEq hCardK).symm

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
