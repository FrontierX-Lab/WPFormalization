import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricTwoCrossingWords
import Papers.WP.Proof.Local.BorderedSource.FiniteCutRootGenus

/-! Replacing one original cuff preserves the type of its actual
complexity-one chamber when the old and new cuffs meet. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open FiniteCut.MarkedCut FiniteCut.GlobalFactory FiniteCut.RegionCompletion
open WP.Geometry.HyperbolicCusps

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable {n r k : ℕ} (κ κ' : Fin r → Classes.Primitive Δ)
variable (hi : Injective κ) (hI : Injective κ')
variable (hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
  (Ico 0 (Classes.length Δ (κ i))))
variable (hS : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ' i)).axis)
  (Ico 0 (Classes.length Δ (κ' i))))
variable (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
variable (hD : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ' i)) (Classes.trace Δ (κ' j)))
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (ι : Fin k ↪ Fin r)

local notation "F" => orderedCut Δ (κ ∘ ι)
local notation "F'" => orderedCut Δ (κ' ∘ ι)
local notation "C" => cutData Δ κ hi hs hd hf β
local notation "C'" => cutData Δ κ' hI hS hD hf β
local notation "hs₀" => fun i : Fin k => hs (ι i)
local notation "hs₁" => fun i : Fin k => hS (ι i)
local notation "hd₀" => fun (i j : Fin k) h => hd (ι i) (ι j) (ι.injective.ne h)
local notation "hd₁" => fun (i j : Fin k) h => hD (ι i) (ι j) (ι.injective.ne h)
local notation "η" => componentEquiv Δ (κ ∘ ι) (hi.comp ι.injective) (hs₀) (hd₀) hf β
local notation "η'" => componentEquiv Δ (κ' ∘ ι) (hI.comp ι.injective) (hs₁) (hd₁) hf β
local notation "p₀" => nativeOrderedParentLabel Δ κ hi hs hd hf β ι
local notation "p₁" => nativeOrderedParentLabel Δ κ' hI hS hD hf β ι

set_option maxHeartbeats 1300000 in
-- Compare the two original finite components and their genuine completed pieces.
/-- If the full original cut is changed at one cuff and the old and new
physical traces meet, the original sides are joined in the same pants for
both cuffs or in distinct pants for both cuffs. -/
theorem actual_intersecting_replacement_nonloop_iff
    (e : Fin r) (hOmit : ∀ j : Fin r, j ∉ range ι ↔ j = e)
    (hKeep : κ' ∘ ι = κ ∘ ι)
    (hMeet : (Classes.trace Δ (κ' e) ∩ Classes.trace Δ (κ e)).Nonempty)
    (hFine : ∀ c, (C).genus c = 0 ∧ (C).boundaryCount c = 3)
    (hFine' : ∀ c, (C').genus c = 0 ∧ (C').boundaryCount c = 3) :
    ((C).edgeVertex (e,0) ≠ (C).edgeVertex (e,1)) ↔
      ((C').edgeVertex (e,0) ≠ (C').edgeVertex (e,1)) := by
  let c := (p₀) ((C).edgeVertex (e,0))
  let c' := (p₁) ((C').edgeVertex (e,0))
  let w := (η).symm c
  let w' := (η').symm c'
  let z := lift Δ F w
  let z' := lift Δ F' w'
  have hz := lift_mem Δ F w
  have hz' := lift_mem Δ F' w'
  have hSet : F' = F := congrArg (orderedCut Δ) hKeep
  have hInside := actual_geometric_replacement_trace_in_omitted_chamber
    Δ κ κ' hi hs hd hD hf β ι e hOmit hKeep hMeet
  have hNew : Classes.trace Δ (κ' e) ⊆ ambientComponentImage Δ F' z := by
    rw [hSet]
    exact hInside
  have hSame := ordered_cuff_coarse_chamber_eq_of_trace_sub
    Δ κ' hI hS hD hf β ι e hOmit z (hSet.symm ▸ hz) hNew
  have hImage : ambientComponentImage Δ F z = ambientComponentImage Δ F' z' := by
    exact (congrArg (fun G => ambientComponentImage Δ G z) hSet.symm).trans hSame
  have hGenus := genus_eq_of_same_ambientComponentImage Δ hf F F' z z' hz hz'
    (orderedCut_simple Δ (κ ∘ ι) (hs₀)) (orderedCut_disjoint Δ (κ ∘ ι) (hd₀))
    (orderedCut_simple Δ (κ' ∘ ι) (hs₁)) (orderedCut_disjoint Δ (κ' ∘ ι) (hd₁)) hImage
  have hG : (cutData Δ (κ ∘ ι) (hi.comp ι.injective) (hs₀) (hd₀) hf β).genus c =
      (cutData Δ (κ' ∘ ι) (hI.comp ι.injective) (hs₁) (hd₁) hf β).genus c' := hGenus
  constructor
  · intro h₀ h₁
    have hG₀ := (native_ordered_single_cuff_four_ended_pants Δ κ hi hs hd hf β ι
      e hOmit h₀ hFine).1
    have hG₁ := (native_ordered_single_cuff_once_ended_torus Δ κ' hI hS hD hf β ι
      e hOmit h₁ (hFine' _)).1
    exact zero_ne_one (hG₀.symm.trans (hG.trans hG₁))
  · intro h₁ h₀
    have hG₀ := (native_ordered_single_cuff_once_ended_torus Δ κ hi hs hd hf β ι
      e hOmit h₀ (hFine _)).1
    have hG₁ := (native_ordered_single_cuff_four_ended_pants Δ κ' hI hS hD hf β ι
      e hOmit h₁ hFine').1
    exact one_ne_zero (hG₀.symm.trans (hG.trans hG₁))

end WP.V5.BoundaryRelabelProposal
