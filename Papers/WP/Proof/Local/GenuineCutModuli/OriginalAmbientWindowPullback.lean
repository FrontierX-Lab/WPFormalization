import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutDescriptorBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.MarkedReference.ActualReferencePantsGenus
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeReferenceAxes
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Every literal original WP window pulls back to a simple reference
cut on the same marked point, accounting for all original labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BasedCarrier
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

private theorem original_raw_cutData_tuple_congr (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ]
    [IsCancelSMul Δ ℍ] {r n : ℕ} (κ η : Fin r → Classes.Primitive Δ)
    (hi : Injective κ) (hi' : Injective η)
    (hs : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ (Classes.representative Δ (κ e)).axis)
      (Ico 0 (Classes.length Δ (κ e))))
    (hs' : ∀ e, InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ ∘ (Classes.representative Δ (η e)).axis)
      (Ico 0 (Classes.length Δ (η e))))
    (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (κ i)) (Classes.trace Δ (κ j)))
    (hd' : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (η i)) (Classes.trace Δ (η j)))
    (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area Δ univ ≠ ⊤) (β : Fin n ≃ ParabolicCuspClass Δ)
    (h : κ = η) : cutData Δ κ hi hs hd hf β = cutData Δ η hi' hs' hd' hf β := by
  subst η
  rfl

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientPullbackDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientPullbackFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

/-- At every original marked point and every genuine ordered original
window, the actual cut pulls back to the reference by the same marked
holonomy and has exactly the same physical lengths and descriptor. -/
theorem exists_original_ambient_window_reference_pullback
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (ρ : FN.MarkedRepresentation P) (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {W : ℝ} (ω : Window (A.model g n ((S).moduli (toUnmarkedClass ρ))) r W) :
    let X := (S).moduli (toUnmarkedClass ρ)
    let B := A.model g n X
    let m := L X
    let Λ := SB.group g n hg X
    let κ := nativeTuple B (hc g n X) m ω
    ∃ (b : Fin r → PSLAxis R) (hb : IsSimpleCut R b) (T : PSL2),
      let η := prescribedNativeTuple R l b
      let hη := prescribedNativeTuple_simple_disjoint R l b hb
      let a := nativeReferencePSLAxis Λ m ∘ κ
      (∀ i, ((a i).deck : PSL2) = T*ρ.val.hom (b i).deck*T⁻¹) ∧
      (∀ i, physicalLength (ρ.val.hom (b i).deck) = B.curves.length (ω.val i)) ∧
      Nonempty ((cutData l.group η hη.1 hη.2.1 hη.2.2
        (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)).Isomorphism
          (descriptor B (hc g n X) m (β X) ω)) := by
  dsimp only
  let X := (S).moduli (toUnmarkedClass ρ)
  let B := A.model g n X
  let m := L X
  let Λ := SB.group g n hg X
  let κ := nativeTuple B (hc g n X) m ω
  let a := nativeReferencePSLAxis Λ m ∘ κ
  let Q := ((S).sourceCusps X).peripheral
  have ha : IsSimpleCut Λ a := nativeReferencePSLAxes_simple Λ m κ
    (nativeTuple_simple B (hc g n X) m ω) (nativeTuple_disjoint B (hc g n X) m ω)
  obtain ⟨T,f,F,hF,hRead,hAct,hAx,hPeripheral⟩ := exists_original_ambient_deck_marking A hc W₀ hg ρ
  have hInv (d : Deck Λ) (w : ℍ) : F.symm ((d : PSL2) • w) = (f.symm d : PSL2) • F.symm w := by
    apply F.injective
    rw [F.apply_symm_apply,hAct,f.apply_symm_apply,F.apply_symm_apply]
  have hAx' (i : Fin r) : IsAxial (f.symm (a i).deck : PSL2) := by
    apply (hAx (f.symm (a i).deck)).mp
    rw [f.apply_symm_apply]
    exact ⟨(a i).axis,(a i).isometry,(a i).period,(a i).period_pos,(a i).translates⟩
  obtain ⟨b,hWord,hb⟩ := exists_geometrically_transported_simple_axes Λ R a ha f.symm F.symm hInv hAx'
  have hbWord (i : Fin r) : (a i).deck = f (b i).deck := by rw [hWord,f.apply_symm_apply]
  have hWord' (i : Fin r) : ((a i).deck : PSL2) = T*ρ.val.hom (b i).deck*T⁻¹ := by rw [hbWord,hRead]
  refine ⟨b,hb,T,hWord',?_,?_⟩
  · intro i
    have hLen : (a i).period = physicalLength ((a i).deck : PSL2) :=
      psl_period_eq_translationLength _ (a i).axis (a i).isometry (a i).period (a i).period_pos (a i).translates
    rw [hWord',physicalLength_conjugate] at hLen
    exact hLen.symm.trans (primitiveEquiv_length B.surface (hc g n X) B.curves m (ω.val i))
  · have hAreaR := actual_reference_native_finite_area (S).reference l
    have hAreaΛ := source_lift_finite_area B.surface (hc g n X) m
    let β₀ := peripheralCuspClassEquiv R l P
    have hIso := nonempty_original_native_cut_isomorphism_of_marking R Λ b a hb ha l m hAreaR hAreaΛ β₀ (β X)
      f hbWord (S).reference.property.2 F hF hAct (fun j => ?_)
    · have hK := prescribedNativeTuple_nativeReferencePSLAxis Λ m κ
      have hDesc := original_raw_cutData_tuple_congr m.group (prescribedNativeTuple Λ m a) κ
        (prescribedNativeTuple_simple_disjoint Λ m a ha).1 (nativeTuple_injective B (hc g n X) m ω)
        (prescribedNativeTuple_simple_disjoint Λ m a ha).2.1 (nativeTuple_simple B (hc g n X) m ω)
        (prescribedNativeTuple_simple_disjoint Λ m a ha).2.2 (nativeTuple_disjoint B (hc g n X) m ω) hAreaΛ (β X) hK
      have hRecorded : cutData m.group (prescribedNativeTuple Λ m a)
          (prescribedNativeTuple_simple_disjoint Λ m a ha).1 (prescribedNativeTuple_simple_disjoint Λ m a ha).2.1
          (prescribedNativeTuple_simple_disjoint Λ m a ha).2.2 hAreaΛ (β X) =
          descriptor B (hc g n X) m (β X) ω := hDesc
      rw [← hRecorded]
      exact hIso
    · obtain ⟨d,hd⟩ := hPeripheral j
      refine ⟨peripheralPrimitive R l P j,peripheralPrimitive Λ m Q j,d,rfl,
        original_sourceCusp_label_eq_peripheralCuspClass A hc W₀ hg β hLabels X j,?_,?_⟩
      · change IsParabolicPSL (l.equivalence (peripheralLift R l P j) : PSL2)
        rw [peripheralLift_project]
        exact (P).parabolic j
      · let d₀ : sourceDeck B.surface := d
        let q₀ : sourceDeck B.surface := Q.generator j
        let p₀ : Deck R := (P).generator j
        have hConj : (f p₀ : sourceDeck B.surface) = d₀*q₀*d₀⁻¹ := hd
        change (f (l.equivalence (l.equivalence.symm p₀)) : sourceDeck B.surface) =
          d₀*m.equivalence (m.equivalence.symm q₀)*d₀⁻¹
        have hp₀ : (f (l.equivalence (l.equivalence.symm p₀)) : sourceDeck B.surface) =
            (f p₀ : sourceDeck B.surface) :=
          congrArg (fun q => (f q : sourceDeck B.surface)) (l.equivalence.apply_symm_apply p₀)
        have hq₀ : d₀*q₀*d₀⁻¹ = d₀*m.equivalence (m.equivalence.symm q₀)*d₀⁻¹ :=
          congrArg (fun q : sourceDeck B.surface => d₀*q*d₀⁻¹) (m.equivalence.apply_symm_apply q₀).symm
        exact hp₀.trans (hConj.trans hq₀)

end WP.V5.GenuineChildCut
