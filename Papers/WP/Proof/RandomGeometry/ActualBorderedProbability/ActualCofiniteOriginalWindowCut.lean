import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualOrderedCutLiftInvariance
import Papers.WP.Proof.RandomGeometry.ActualBorderedProbability.ActualSourceOrderedCutLift
import Papers.WP.Proof.Critical.TrueCutRecording.Window

/-! The canonical native cut catalogue and the original physical window
catalogue agree on the same ordered tuple and labelled cusp source. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut CompleteFiniteType

variable {n r : ℕ} (Γ : CofiniteSurfaceGroup) (C : LabelledCuspGeometry Γ.val n)
local instance originalWindowNativeDiscrete : DiscreteTopology C.lift.group := C.discrete
local instance originalWindowNativeFree : IsCancelSMul C.lift.group ℍ := C.free
local notation "Δ" => C.lift.group
local notation "hf" => actual_reference_native_finite_area Γ C.lift
local notation "B" => actualCofiniteQuotientSource Γ C
local notation "hR" => actualCofiniteQuotientSource_regularity Γ C
local notation "m" => completeBorderedGeometry_originalMatrixLift Δ hf
local notation "k" => chosenSourceLift (B).surface
local notation "Λ" => sourceGroup (B).surface hR
local notation "P" => (actualCofiniteQuotientSource_groupCusps Γ C hR).peripheral

local instance originalWindowMatrixDiscrete : DiscreteTopology (m).group := C.discrete
local instance originalWindowMatrixFree : IsCancelSMul (m).group ℍ := C.free
local instance originalWindowChosenDiscrete : DiscreteTopology (k).group :=
  source_lift_discrete (B).surface k
local instance originalWindowChosenFree : IsCancelSMul (k).group ℍ :=
  source_lift_free (B).surface k

set_option maxHeartbeats 800000 in
-- The two dependent descriptors use the same primitive proofs and exact peripheral deck words.
/-- The original finite window computes an isomorphic cut descriptor in
its canonical coherent lift, including the literal cusp and edge labels. -/
theorem actual_cofinite_original_window_cut_isomorphism {W : ℝ} (σ : Window B r W) :
    let κ : Fin r → Classes.Primitive Δ := σ.val
    let hs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ i)).axis)
      (Ico 0 (Classes.length Δ (κ i))) := σ.property.2.1
    Nonempty ((cutData Δ κ σ.property.1 hs σ.property.2.2.1 hf
      (peripheralCuspClassEquiv Γ.val C.lift C.peripheral)).Isomorphism
        (descriptor B rfl k (peripheralCuspClassEquiv Λ k P) σ)) := by
  intro κ hs
  let Γₛ : CofiniteSurfaceGroup := ⟨Λ,
    (actualCofiniteQuotientSource_group Γ C hR).symm ▸ Γ.property⟩
  let hi : Injective κ := σ.property.1
  let hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)) :=
    σ.property.2.2.1
  let a := nativeReferencePSLAxis Λ m ∘ κ
  let ha := nativeReferencePSLAxes_simple Λ m κ hs hd
  let hA := prescribedNativeTuple_simple_disjoint Λ k a ha
  have hOrig := actual_ordered_tuple_cut_isomorphism_of_coherent_lifts Γₛ P m k κ hi hs hd
  dsimp only at hOrig
  have hNative : nativeTuple B rfl k σ = prescribedNativeTuple Λ k a := by
    funext i
    change primitiveEquiv (B).surface rfl (B).curves k (σ.val i) =
      Classes.classOf (k).group (WP.V5.Local.WordMinimum.nativePrimitiveAxis Λ k (a i))
    rw [actual_source_primitiveEquiv_eq_nativePrimitiveAxis (B).surface hR]
    exact congrArg (fun v : PSLAxis Λ =>
      Classes.classOf (k).group (WP.V5.Local.WordMinimum.nativePrimitiveAxis Λ k v))
      (actual_complete_originalMatrixLift_axisToPSL Δ hf (κ i) hR)
  have hDesc : descriptor B rfl k (peripheralCuspClassEquiv Λ k P) σ =
      originalLiftCutData Γₛ P k a ha := by
    exact actual_native_cutData_eq_of_tuple (source_lift_finite_area (B).surface rfl k)
      (peripheralCuspClassEquiv Λ k P) (nativeTuple B rfl k σ)
      (prescribedNativeTuple Λ k a) (nativeTuple_injective B rfl k σ) hA.1
      (nativeTuple_simple B rfl k σ) hA.2.1 (nativeTuple_disjoint B rfl k σ) hA.2.2 hNative
  rw [hDesc,← actual_cofinite_originalMatrixLift_cusp_equiv Γ C]
  exact hOrig

end WP.V5.GenuineChildCut
