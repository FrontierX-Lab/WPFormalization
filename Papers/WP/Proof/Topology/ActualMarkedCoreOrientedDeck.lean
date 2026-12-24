import Papers.WP.Proof.Topology.ActualMarkedCoreLoopDeck
import Papers.WP.Proof.Topology.CanonicalFreeCirclePeriod
import Papers.WP.Proof.Geometry.ActualCorePI1.RoutedPeriod
import Papers.WP.Proof.Geometry.ActualFiniteCutCoreRetraction

/-! The canonical based boundary loops are the actual oriented end deck elements. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false


open Set FundamentalGroup unitInterval
open scoped UpperHalfPlane MatrixGroups
open LeanEval.Topology.ClassificationOfSurfaces

namespace WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels

open ConvexDomain PrimitiveAxisBridge WP.V5.Stage1.CorePI1
open WP.Topology WP.Topology.CanonicalOrientableBoundary

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hf : OrbitSurface.area Δ univ ≠ ⊤)

local notation "D" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "hi" => pieceDomain_invariant Δ F z
local notation "Ke" => finiteCutCompactCore Δ F z hz
local notation "Bfree" => markedCoreBoundary Δ F hs hd z hz hf
local notation "J" => markedIndex Δ F z
local notation "r" => markedPeriod Δ F hs hd z hz
local notation "m" => markedCircleMap Δ F hs hd z hz hf
local notation "deck" => markedEndDeck Δ F hs hd z hz

set_option maxHeartbeats 1300000 in
/-- Every original canonical cuff, based by an actual lifted path, gives
the same original primitive end deck element, with its genuine sign. -/
theorem actual_marked_core_oriented_deck {g b : ℕ}
    (U : StandardOrientable.PairModel Ke Bfree g b) (hvalid : 1 ≤ g ∨ 1 ≤ b)
    (v : Quot (OrientableRel g b)) :
    ∃ (L : Fin b ≃ J) (e : FundamentalGroup (Quot (OrientableRel g b)) v ≃* D)
      (p : ∀ j : Fin b, Path v (freeArc g b j 0)) (ε : Fin b → ℤ),
      ∀ j, IsUnit (ε j) ∧
        e (routedLoopClass (p j) (canonicalBoundaryLoop g b hvalid j)) = (deck (L j)) ^ (ε j) := by
  classical
  obtain ⟨L,E,hE⟩ := actual_marked_circles_transport_along_pair Δ F hs hd z hz hf U hvalid
  let S := Quot (OrientableRel g b)
  let U₀ := U.homeomorph.trans (StandardOrientable.orientableModelHomeomorph g b hvalid)
  let T := (finiteCutCoreHomotopyEquiv Δ F z hz hf).symm.trans U₀.toHomotopyEquiv
  obtain ⟨x,hx⟩ := restrictedProjection_surjective D C (U₀.symm v).val
  have hPx : T.toFun (restrictedProjection D C x) = v := by
    rw [hx]
    change U₀ (finiteCutCoreRetraction Δ F z hz hf (U₀.symm v).val) = v
    rw [finiteCutCoreRetraction_fixed,U₀.apply_symm_apply]
  let Φ := Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq T
    (restrictedProjection D C x) v hPx
  let hConv := pieceDomain_geodesicallyConvex Δ F z
  let Ψ := fundamentalGroupEquiv D C hi hConv x
  let e := (Φ.symm.trans Ψ).trans (MulEquiv.inv' D).symm
  let : ContractibleSpace C := domain_contractible C hConv ⟨x.val,x.property⟩
  have hAt (j : Fin b) :
      ∃ (p₀ : Path v (freeArc g b j 0)) (ε : ℤ), IsUnit ε ∧
        e (routedLoopClass p₀ (canonicalBoundaryLoop g b hvalid j)) = (deck (L j)) ^ ε := by
    let i := L j
    let γ := deck i
    obtain ⟨s,hS⟩ := QuotientAddGroup.mk_surjective (E j 0)
    have hS' : E j 0 = (s : AddCircle (r i)) := hS.symm
    obtain ⟨y,q,hq⟩ := marked_period_is_original_deck_loop Δ F hs hd z hz hf i s
    let p : Path x y := PathConnectedSpace.somePath x y
    let p₁ := p.map (continuous_restrictedProjection D C)
    let q₁ := projectedLoop D C hi γ q
    let f : C(AddCircle (r i),AddCircle (1 : ℝ)) := ⟨(E j).symm,(E j).symm.continuous⟩
    let G := freeCircleContinuousMap g b hvalid j
    let hF := ((congrArg G) ((E j).symm_apply_eq.mpr hS)).trans
      (freeCircleContinuousMap_zero g b hvalid j)
    have hValue (a : AddCircle (r i)) : T.toFun (m ⟨i,a⟩).val = G (f a) := by
      change U₀ (finiteCutCoreRetraction Δ F z hz hf (m ⟨i,a⟩).val) = _
      rw [finiteCutCoreRetraction_fixed]
      have hh := hE j ((E j).symm a)
      rw [(E j).apply_symm_apply] at hh
      exact hh
    have hQ (t : I) : T.toFun (q₁ t) = (G.comp f) (periodCircleLoop (r i) s t) := by
      change T.toFun (projectedLoop D C hi γ q t) = _
      rw [hq]
      exact hValue _
    have hY : T.toFun (restrictedProjection D C y) = freeArc g b j 0 := by
      rw [←q₁.source,hQ,(periodCircleLoop (r i) s).source]
      exact hF
    let p₀ := (p₁.map T.toFun.continuous).cast hPx.symm hY.symm
    obtain ⟨u,hu,hU⟩ := marked_period_to_canonical_cuff g b hvalid j
      (markedPeriod_ne_zero Δ F hs hd z hz i) (E j) s hS'
    have hLocal : FundamentalGroup.mapOfEq T.toFun hY
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q₁)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (canonicalBoundaryLoop g b hvalid j)) ^ u := by
      have hP : (q₁.map T.toFun.continuous).cast hY.symm hY.symm =
          ((periodCircleLoop (r i) s).map (G.comp f).continuous).cast hF.symm hF.symm := by
        apply Path.ext
        funext t
        exact hQ t
      rw [FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
        ←Path.Homotopic.Quotient.mk_cast,hP]
      rw [FundamentalGroup.mapOfEq_apply,←Path.Homotopic.Quotient.mk_map,
        ←Path.Homotopic.Quotient.mk_cast] at hU
      exact hU
    let qS := canonicalBoundaryLoop g b hvalid j
    let cQ := routedLoopClass p₁ q₁
    let cS := routedLoopClass p₀ qS
    have hΦ : Φ cQ = cS ^ u := by
      change Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq T _ _ hPx cQ = _
      rw [Hatcher.fundamentalGroupMulEquivOfHomotopyEquivOfEq_apply]
      change FundamentalGroup.mapOfEq T.toFun hPx (routedLoopClass p₁ q₁) = _
      rw [mapOfEq_routedLoopClass _ hPx hY,hLocal,map_zpow,routedLoopHom_apply_mk]
    have hΨ : Ψ cQ = MulOpposite.op γ :=
      fundamentalGroupEquiv_routed_projectedLoop D C hi hConv γ p q
    have he : e (cS ^ u) = γ⁻¹ := by
      rw [←hΦ]
      change (MulEquiv.inv' D).symm (Ψ (Φ.symm (Φ cQ))) = _
      rw [Φ.symm_apply_apply,hΨ]
      rfl
    rcases Int.isUnit_iff.mp hu with rfl | rfl
    · refine ⟨p₀,-1,by simp,?_⟩
      simpa only [zpow_one,zpow_neg_one] using he
    · refine ⟨p₀,1,by simp,?_⟩
      have hh := congrArg Inv.inv he
      simpa only [zpow_neg_one,map_inv,inv_inv,zpow_one] using hh
  choose p ε hp using hAt
  exact ⟨L,e,p,ε,hp⟩

end WP.Geometry.HyperbolicModel.FiniteCut.PhysicalCuspLabels
