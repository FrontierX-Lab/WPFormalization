import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceFlipMarkingData
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedDescriptorFlip

/-! The actual original ordered-stabilizer flips are exactly the physical
flip automorphisms of the literal complete native cut descriptor. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WordMinimum WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.V5.Spectral.ActualCuspCountProof
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

private theorem cutData_congr_original_tuple (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] {r n : ℕ} (κ η : Fin r → Classes.Primitive Δ)
    (hi : Injective κ) (hi' : Injective η)
    (hs : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e))))
    (hs' : ∀ e, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (η e)).axis)
      (Ico 0 (Classes.length Δ (η e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j)))
    (hf : OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ) (he : κ = η) :
    cutData Δ κ hi hs hd hf β = cutData Δ η hi' hs' hd' hf β := by
  subst η
  rfl

universe u v w
variable {P₀ : PsiTheory} {G₀ : WeilPeterssonGeometry.{u,v} P₀}
  {H₀ : HyperbolicCurveGeometry.{u,v,w} G₀} {A₀ : AmbientRealization H₀}
  {hc : CompleteAmbient A₀} {B : SourceBundle A₀ hc}
  (W₀ : ClassicalWPSource B) {g n r : ℕ} {hg : WP.Stable g n} (S : ClassicalWPTypeSource B g n hg)
  (l : SL2Lift (Deck S.reference.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (b : Fin r → PSLAxis S.reference.val) (hs : IsSimpleCut S.reference.val b)
local notation "Γ" => S.reference.val
local notation "Δ" => l.group
local notation "P" => S.referencePeripheral
local notation "M" => S.markingGroup
local notation "κ" => prescribedNativeTuple Γ l b
local notation "hTuple" => prescribedNativeTuple_simple_disjoint Γ l b hs
local notation "hI" => (hTuple).1
local notation "hS" => (hTuple).2.1
local notation "hD" => (hTuple).2.2
local notation "hf" => actual_reference_native_finite_area S.reference l
local notation "β" => peripheralCuspClassEquiv Γ l P
local notation "D" => cutData Δ κ hI hS hD hf β

/-- Each reversal in the actual original oriented marking stabilizer
preserves the exact original finite native descriptor. -/
theorem native_descriptor_flip_of_reference_ordered_flip
    (ε : Fin r → Bool) (hFlip : ReferenceOrderedCutFlip M b ε) : (D).FlipPreserves ε := by
  by_cases hEmpty : Nonempty (Fin r)
  · let i₀ := Classical.choice hEmpty
    let a := nativeReferencePSLAxis Γ l ∘ κ
    have hA : IsSimpleCut Γ a := nativeReferencePSLAxes_simple Γ l κ hS hD
    have hCan : prescribedNativeTuple Γ l a = κ := prescribedNativeTuple_nativeReferencePSLAxis Γ l κ
    have hChosen (i : Fin r) : a i = nativeReferencePSLAxis Γ l (prescribedNativeTuple Γ l a i) := by
      rw [hCan]
      rfl
    obtain ⟨f,hGeo,δ,hWords⟩ := original_reference_flip_marking_data S l b ε hFlip
    obtain ⟨hLabels,F,hF,hAct⟩ := hGeo
    let W := markedLiftedWallEquiv Γ a hA f δ ε hWords
    obtain ⟨σ,hW⟩ := exists_original_marked_wall_sides Γ a hA f δ ε hWords F hF hAct
    let E := signedLiftedWallChamberEquiv Γ a hA (exists_incident_lifted_wall Γ a hA i₀) W σ hW
    have hE (g : Deck Γ) (c : Vertex Γ a) :
        E (componentAction Γ a g c) = componentAction Γ a (f g) (E c) :=
      signedLiftedWallChamberEquiv_equivariant_of_deck_sides Γ a hA (exists_incident_lifted_wall Γ a hA i₀)
        f W σ hW (markedLiftedWallEquiv_moveWall Γ a hA f δ ε hWords)
        (exists_original_deck_wall_side_transport Γ a hA) g c
    let c := prescribedNativeTuple Γ l a
    let h := prescribedNativeTuple_simple_disjoint Γ l a hA
    let D' := cutData Δ c h.1 h.2.1 h.2.2 hf β
    have hD' : D' = D := cutData_congr_original_tuple Δ c κ h.1 hI h.2.1 hS h.2.2 hD hf β hCan
    have hArea : area Γ univ ≠ ⊤ := S.reference.property.2
    have hCusp (j : Fin n) : originalNativeMarkedVertexEquiv Γ l a hA f E hE
        (FiniteCut.GlobalFactory.cuspVertex Δ (orderedCut Δ c) (β j)) =
        FiniteCut.GlobalFactory.cuspVertex Δ (orderedCut Δ c) (β j) := by
      let p := peripheralPrimitive Γ l P j
      have hB : β j = Quotient.mk (parabolicCuspSetoid Δ) p := rfl
      have hPR : l.equivalence p.val = (P).generator j := peripheralLift_project Γ l P j
      obtain ⟨d,hd⟩ := hLabels j
      have hPar : IsParabolicPSL (l.equivalence p.val : PSL2) := by rw [hPR]; exact (P).parabolic j
      have hWord : f (l.equivalence p.val) = d*l.equivalence p.val*d⁻¹ := by rw [hPR]; exact hd
      rw [hB]
      exact originalNativeMarkedVertexEquiv_cuspVertex Γ l a hA f E hE p hPar d hWord
    have hSide (i : Fin r) (j : Fin 2) : originalNativeMarkedVertexEquiv Γ l a hA f E hE
        (sideVertex Δ c h.1 h.2.1 h.2.2 (i,j)) =
        sideVertex Δ c h.1 h.2.1 h.2.2 (i, if ε i then j.rev else j) :=
      originalNativeMarkedVertexEquiv_sideVertex Γ l a hA hArea i₀ f δ ε hWords F hF hAct σ hW hE i (hChosen i) j
    rw [← hD']
    exact nativeCutDescriptorFlip_of_marked_vertices Γ l a hA hf β f E hE ε F hAct hCusp hSide
  · exact ⟨Equiv.refl _,fun _ => rfl,fun _ => rfl,fun i _ => (hEmpty ⟨i⟩).elim⟩

include W₀ in
/-- The original ordered marking reversals and the actual labelled cut
symmetries agree with the same physical edge signs. -/
theorem reference_ordered_flip_iff_native_descriptor
    (ε : Fin r → Bool) : ReferenceOrderedCutFlip M b ε ↔ (D).FlipPreserves ε :=
  ⟨native_descriptor_flip_of_reference_ordered_flip S l b hs ε,
    reference_ordered_flip_of_native_descriptor_automorphism W₀ S l b hs ε⟩

include W₀ in
/-- The exact original covering degree in the WP denominator is the
literal original native descriptor orientation-stabilizer index. -/
theorem original_reference_cut_orientation_index
    : Nat.card (referenceOrderedTupleStabilizer M (fun i => (b i).deck) ⧸
        referenceOrderedOrientedStabilizer M b) = (D).orientationStabilizerIndex := by
  exact referenceOrderedOrientation_card_eq_of_flip M b l D (reference_ordered_flip_iff_native_descriptor W₀ S l b hs)

end WP.V5.GenuineChildCut
