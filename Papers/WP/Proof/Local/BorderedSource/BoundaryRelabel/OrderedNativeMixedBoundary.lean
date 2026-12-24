import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeCofiniteMixedCutCore
import Papers.WP.Proof.Topology.ActualOppositeSideCircles
import Papers.WP.Proof.Local.CoreSL.BoundaryFactory
import Papers.WP.Proof.Local.NativeCoreCoordinates.FiniteCut

/-! Read the actual root chamber's ordered physical axes from the ordered
native matrix cut, including the exact length of each signed side. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CoreMarking
open WP.V5.Local.CoreSL WP.V5.NativeCoordinates WP.V5.ActualCutFibre
open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory ConvexDomain FiniteCut.IntrinsicBoundary
open WP.Geometry.HyperbolicCusps

variable (Γ : CofiniteSurfaceGroup) (l : SL2Lift (Deck Γ.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n k : ℕ}
  (κ : Fin k → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ e, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ e)).axis)
    (Ico 0 (Classes.length l.group (κ e))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)

local notation "Δ" => l.group
local notation "F" => orderedCut l.group κ
local notation "hS" => orderedCut_simple l.group κ hs
local notation "hD" => orderedCut_disjoint l.group κ hd
local notation "C" => cutData l.group κ hi hs hd hf β
local notation "α" => componentEquiv l.group κ hi hs hd hf β

variable (c : Fin (cutData l.group κ hi hs hd hf β).components)

local notation "v" => (α).symm c
local notation "z" => GlobalFactory.lift l.group F v
local notation "hz" => GlobalFactory.lift_mem l.group F v
local notation "Γc" => cutSurface Γ.val l F z
local notation "D" => pieceGroup l.group F z
local notation "U" => pieceDomain l.group F z

/-- The actual chamber coherent lift has exactly the native matrix subgroup. -/
def orderedNativeMixedLift : SL2Lift (Deck Γc) :=
  withNativeGroup _ (cutLift Γ.val l F z) D (cutLift_group Γ.val l F z).symm

local instance orderedNativeMixedLiftDiscrete :
    DiscreteTopology (orderedNativeMixedLift Γ l κ hi hs hd hf β c).group :=
  inferInstanceAs (DiscreteTopology D)

local instance orderedNativeMixedLiftFree :
    IsCancelSMul (orderedNativeMixedLift Γ l κ hi hs hd hf β c).group ℍ :=
  inferInstanceAs (IsCancelSMul D ℍ)

variable {b : ℕ}
  (e : Fin b ≃ {s : Fin k × Fin 2 // (cutData l.group κ hi hs hd hf β).edgeVertex s = c})

private def actualSideComponentOrder :
    Fin b ≃ ConnectedComponents (boundary D U) :=
  e.trans ((Equiv.subtypeEquivRight fun _ => ((α).eq_symm_apply).symm).trans
    (sideFiberEquiv l.group κ hi hs hd v).symm)

private def actualAxisOrder : Fin b ≃ Fin (cutBoundaryCount l.group F z) :=
  (actualSideComponentOrder Γ l κ hi hs hd hf β c e).trans
    (cutBoundaryIndex l.group F hS hD z hz).symm

/-- Complete native physical boundary system in the chosen literal signed
side order of the same marked cut. -/
def orderedNativeMixedBoundary : BoundarySystem Γc b := by
  let m := orderedNativeMixedLift Γ l κ hi hs hd hf β c
  let i := actualAxisOrder Γ l κ hi hs hd hf β c e
  let hCore := native_cofinite_pieceDomain_eq_core Γ l κ hs hd z hz
  exact boundarySystemOfSL Γc m U hCore (fun j => cutBoundaryAxis l.group F hS hD z hz (i j))
    (fun j => cutBoundaryAxis_frontier l.group F hS hD z hz (i j))
    ((cutPhysicalPoint_bijective l.group F hS hD z hz).comp i.bijective)
    (fun j => cutPhysicalPoint_trace l.group F hS hD z hz (i j))

/-- Each ordered boundary length is the precise period of its original
ambient native class, with both incident signs retained in the order. -/
theorem orderedNativeMixedBoundary_lengths (j : Fin b) :
    (orderedNativeMixedBoundary Γ l κ hi hs hd hf β c e).lengths j =
      Classes.length l.group (κ (e j).val.1) := by
  let K := actualSideComponentOrder Γ l κ hi hs hd hf β c e j
  let p := physicalIndex l.group F z hz hf hS hD
  let j' := p.symm K
  have hIndex : cutBoundaryIndex l.group F hS hD z hz (actualAxisOrder Γ l κ hi hs hd hf β c e j) =
      p j' :=
    ((cutBoundaryIndex l.group F hS hD z hz).apply_symm_apply K).trans
      (p.apply_symm_apply K).symm
  change (cutBoundaryAxis l.group F hS hD z hz (actualAxisOrder Γ l κ hi hs hd hf β c e j)).period = _
  unfold cutBoundaryAxis cutBoundaryClass
  rw [hIndex]
  change (OriginalBD.borderedGeometry l.group F z hz hf hS hD).curves.length
    ((boundaryRealization l.group F z hz hf hS hD).curve j') = _
  rw [physicalCurve_period]
  have hMark : markedSideEquiv l.group κ hi hs hd ⟨v,p j'⟩ = (e j).val := by
    rw [p.apply_symm_apply K]
    let e' := Equiv.subtypeEquivRight (fun s : Fin k × Fin 2 =>
      ((α).eq_symm_apply (y := sideVertex l.group κ hi hs hd s) (x := c)).symm)
    have h := (sideFiberEquiv l.group κ hi hs hd v).apply_symm_apply (e' (e j))
    exact congrArg Subtype.val h
  have h := markedSideEquiv_forward l.group κ hi hs hd v (p j')
  rw [hMark] at h
  exact congrArg (Classes.length l.group) h.symm

open OppositeRegluing

/-- The chosen intrinsic boundary generator belongs to the exact native
signed half-wall of the original cofinite cut. -/
theorem ordered_native_mixed_boundary_halfwall
    (s : Fin k × Fin 2)
    (e' : Fin b ≃ {s' : Fin k × Fin 2 // (C).edgeVertex s' = (C).edgeVertex s})
    (j : Fin b) (hj : e' j = ⟨s,rfl⟩) :
    let c₀ := (C).edgeVertex s
    let v₀ := (α).symm c₀
    let z₀ := GlobalFactory.lift Δ F v₀
    let hz₀ := GlobalFactory.lift_mem Δ F v₀
    let g := sideDeck Δ κ hi hs hd hf β s.1 s.2
    let A := cutLiftPrimitiveAxis Δ F hS hD z₀ hz₀ (κ s.1)
      (orderedCutEquiv Δ κ hi s.1).property g (sideLine_frontier Δ κ hi hs hd hf β s.1 s.2)
    pslConjugateOrInverse
      (WP.V5.Local.CoreSL.axisToPSL (cutSurface Γ.val l F z₀)
        (orderedNativeMixedLift Γ l κ hi hs hd hf β c₀) A).deck
      ((orderedNativeMixedBoundary Γ l κ hi hs hd hf β c₀ e').axis j).deck := by
  let c₀ := (C).edgeVertex s
  let v₀ := (α).symm c₀
  let z₀ := GlobalFactory.lift Δ F v₀
  let hz₀ := GlobalFactory.lift_mem Δ F v₀
  let R := cutSurface Γ.val l F z₀
  let m := orderedNativeMixedLift Γ l κ hi hs hd hf β c₀
  let _ : IsCancelSMul m.group ℍ := inferInstanceAs (IsCancelSMul (pieceGroup Δ F z₀) ℍ)
  let g := sideDeck Δ κ hi hs hd hf β s.1 s.2
  let A := cutLiftPrimitiveAxis Δ F hS hD z₀ hz₀ (κ s.1)
    (orderedCutEquiv Δ κ hi s.1).property g (sideLine_frontier Δ κ hi hs hd hf β s.1 s.2)
  let i := actualAxisOrder Γ l κ hi hs hd hf β c₀ e' j
  let q := sideBoundaryIndex Δ κ hi hs hd hf β s.1 s.2
  have hIndex : cutBoundaryIndex Δ F hS hD z₀ hz₀ i = physicalIndex Δ F z₀ hz₀ hf hS hD q := by
    change (cutBoundaryIndex Δ F hS hD z₀ hz₀)
      ((cutBoundaryIndex Δ F hS hD z₀ hz₀).symm (actualSideComponentOrder Γ l κ hi hs hd hf β c₀ e' j)) = _
    rw [Equiv.apply_symm_apply]
    let K := sideFiberEquiv Δ κ hi hs hd v₀
    apply K.injective
    rw [show actualSideComponentOrder Γ l κ hi hs hd hf β c₀ e' j =
      K.symm ((Equiv.subtypeEquivRight fun _ => ((α).eq_symm_apply).symm) (e' j)) from rfl,
      Equiv.apply_symm_apply]
    apply Subtype.ext
    change (e' j).val = markedSideEquiv Δ κ hi hs hd ⟨v₀,physicalIndex Δ F z₀ hz₀ hf hS hD q⟩
    rw [hj]
    have hLabel := halfSideEquiv_forward Δ κ hi hs hd hf β c₀ q
    have hNamed : (halfSideEquiv Δ κ hi hs hd hf β c₀ q).val = s := by
      change (halfSideEquiv Δ κ hi hs hd hf β c₀
        ((halfSideEquiv Δ κ hi hs hd hf β c₀).symm ⟨s,rfl⟩)).val = _
      rw [Equiv.apply_symm_apply]
    exact hNamed.symm.trans hLabel
  have hCls : (cutBoundaryClass Δ F hS hD z₀ hz₀ i).val = Classes.classOf (pieceGroup Δ F z₀) A := by
    rw [cutBoundaryClass,hIndex]
    change (liftBoundaryClass Δ F z₀ hz₀ hS hD
      (sideRawLift Δ κ hi hs hd hf β s.1 s.2)).val = _
    have h := sideRawLift_class Δ κ hi hs hd hf β s.1 s.2
    unfold liftBoundaryClass
    dsimp only
    have hA : (cutLiftPrimitiveAxis Δ F hS hD z₀ hz₀
      (sideRawLift Δ κ hi hs hd hf β s.1 s.2).val.1.val
      (sideRawLift Δ κ hi hs hd hf β s.1 s.2).val.1.property
      (sideRawLift Δ κ hi hs hd hf β s.1 s.2).val.2
      (sideRawLift Δ κ hi hs hd hf β s.1 s.2).property) = A := by
      have congrAxis {a b : Classes.Primitive Δ} (hab : a = b)
          (ha : a ∈ F) (hb : b ∈ F)
          (hA : axisLift Δ a g ⊆ frontier (pieceDomain Δ F z₀))
          (hB : axisLift Δ b g ⊆ frontier (pieceDomain Δ F z₀)) :
          cutLiftPrimitiveAxis Δ F hS hD z₀ hz₀ a ha g hA =
            cutLiftPrimitiveAxis Δ F hS hD z₀ hz₀ b hb g hB := by
        subst b
        rfl
      exact congrAxis h _ _ _ _
    rw [hA]
  let a := cutBoundaryAxis Δ F hS hD z₀ hz₀ i
  have hab : Classes.classOf (pieceGroup Δ F z₀) A = Classes.classOf (pieceGroup Δ F z₀) a :=
    hCls.symm.trans (Classes.class_representative _ _).symm
  let E := axisDeckEquiv R m
  change pslConjugateOrInverse (E A.deck) (E a.deck)
  obtain ⟨p,hp | hp⟩ := (Classes.class_eq_iff (pieceGroup Δ F z₀) A a).mp hab
  · exact ⟨E p,Or.inl (by rw [hp,map_mul,map_mul,map_inv])⟩
  · exact ⟨E p,Or.inr (by rw [hp,map_mul,map_mul,map_inv,map_inv])⟩

#print axioms ordered_native_mixed_boundary_halfwall

#print axioms orderedNativeMixedLift
#print axioms orderedNativeMixedBoundary
#print axioms orderedNativeMixedBoundary_lengths

end WP.V5.BoundaryRelabelProposal
