import Papers.WP.Proof.Local.GenuineCutModuli.ActualOrderedVertexEuler

/-! Keep the chosen lift and its actual covering group in the incidence theorem. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

open WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
universe u v w u₁
variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u, v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u, v, w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n r : ℕ} {hg : WP.Stable g n}
  (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b c : Fin r → PSLAxis S.reference.val) (hb : IsSimpleCut S.reference.val b)
  (hc' : IsSimpleCut S.reference.val c)
local notation "Γ" => S.reference.val
local notation "Δ" => l.group
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "κ" => prescribedNativeTuple Γ l b

open WP.V5.Local.BorderedSource WP.External.ShortFillingGeometry
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory

local notation "D" => orderedReferenceDescriptor S l b hb

set_option maxHeartbeats 1300000 in
-- The two incident lifts must remain distinct even if their vertices coincide downstairs.
theorem reference_euler_incidence :
    ∃ V : Fin (D).components ≃ DownstairsVertex Γ b,
      (∀ i, ∃ (x : Vertex Γ b) (z : ℍ) (_ : z ∈ componentRegion Γ b x),
        V i = downstairsComponent Γ b x ∧
        ∀ (Y : QuotientSurface.{u₁}) (R : Set Y.Point),
          realizesChamber Y R (FiniteCut.pieceGroup Δ (orderedCut Δ κ) z) →
          realizedEuler Y R (orderedVertexEuler (D) i)) ∧
      (∀ j, ∃ v : Vertex Γ b, V ((D).cuspVertex j) = downstairsComponent Γ b v ∧
        componentAction Γ b ((P).generator j) v = v) ∧
      ∀ i, ∃ v : Fin 2 → Vertex Γ b, v 0 ≠ v 1 ∧ ∀ j,
        V ((D).edgeVertex (i,j)) = downstairsComponent Γ b (v j) ∧
        (orderedLiftedWall Γ b i 1).val ⊆ frontier (componentRegion Γ b (v j)) := by
  let h := prescribedNativeTuple_simple_disjoint Γ l b hb
  let hf := actual_reference_native_finite_area S.reference l
  let e := peripheralCuspClassEquiv Γ l P
  let V := (componentEquiv Δ κ h.1 h.2.1 h.2.2 hf e).symm
  let N := originalNativeCutDownstairsVertexEquiv Γ l b
  refine ⟨V.trans N,?_,?_,?_⟩
  · intro i
    let z := FiniteCut.GlobalFactory.lift Δ (orderedCut Δ κ) (V i)
    have hz := lift_mem Δ (orderedCut Δ κ) (V i)
    have hz' : z ∈ cutOpen Γ b := (prescribedNativeTuple_cutOpen Γ l b) ▸ hz
    let x := ConnectedComponents.mk (⟨z,hz'⟩ : CutPoint Γ b)
    have hx : z ∈ componentRegion Γ b x := ⟨hz',rfl⟩
    refine ⟨x,z,hx,?_,fun Y R => native_vertex_euler_model Δ hf e κ h.1 h.2.1 h.2.2 i⟩
    have he : factoryVertex Δ (orderedCut Δ κ) z hz = V i :=
      lift_component Δ (orderedCut Δ κ) (V i)
    exact (congrArg N he.symm).trans
      (originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l b x z hx)
  · intro j
    let p := peripheralPrimitive Γ l P j
    have he : l.equivalence p.val = (P).generator j := l.equivalence.apply_symm_apply _
    obtain ⟨v,hv,_⟩ := parabolic_fixes_unique_native_component Γ b hb _ ((P).parabolic j)
    refine ⟨v,?_,hv⟩
    have hv' : componentAction Γ b (l.equivalence p.val) v = v := by rwa [he]
    have hj : V ((D).cuspVertex j) = cuspVertex Δ (orderedCut Δ κ) (e j) :=
      V.apply_symm_apply _
    exact (congrArg N hj).trans (original_native_cusp_vertex_of_fixed_word Γ l b p v hv')
  · intro i
    obtain ⟨g,hg⟩ := exists_original_native_axisLift_eq_ordered Γ l b i 1
    choose v z hz hL hS using fun j : Fin 2 =>
      exists_original_native_chamber_side Γ l b hb i 1 g hg (finTwoEquiv j)
    refine ⟨v,?_,fun j => ⟨?_,hL j⟩⟩
    · intro hh
      obtain ⟨t,_,hT⟩ := native_chamber_side_iff_affine_sign Γ l b hb i 1 g hg
      have h0 := hT (v 0) (z 0) (hz 0)
      have h1 := hT (v 1) (z 1) (hz 1)
      rw [hS 0,hh] at h0
      rw [hS 1] at h1
      exact (by decide : ¬ (finTwoEquiv (0 : Fin 2) = true ↔ finTwoEquiv (1 : Fin 2) = true))
        (h0.trans h1.symm)
    · have hj : V ((D).edgeVertex (i,j)) = sideVertex Δ κ h.1 h.2.1 h.2.2 (i,j) :=
        V.apply_symm_apply _
      have hs := original_sideVertex_eq_factoryVertex_of_ordered Γ l b hb i 1 g hg
        (v j) (z j) (hz j) (hL j) j (hS j)
      exact (congrArg N (hj.trans hs)).trans
        (originalNativeCutDownstairsVertexEquiv_factoryVertex Γ l b (v j) (z j) (hz j))

end WP.V5.GenuineChildCut
