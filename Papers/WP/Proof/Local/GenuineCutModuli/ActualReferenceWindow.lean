import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceTupleGeometry
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedPSLWindowTransport
import Papers.WP.Proof.Geometry.ActualFinitePrimitive.Finite

/-! Transport the entire fixed ordered reference family into the original
complete WP sample, with its actual lengths, chamber groups and cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.BasedCarrier WP.V5.ActualCutFibre
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
    {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) (J : ClassicalBorderedSlices W₀)
    {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg

include J in
/-- A simple reference family on the ordinary complete marked source gives
an actual original source window of exactly the same ordered reference
words and physical lengths, together with its native chamber and cusp data. -/
theorem actual_reference_ordered_window
    (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hc β W₀ hg)
    (ρ : MarkedRepresentation (S).referencePeripheral)
    (l₀ : SL2Lift (Deck (S).reference.val)) [DiscreteTopology l₀.group] [IsCancelSMul l₀.group ℍ]
    (l : SL2Lift (Deck (FN.markedImage ρ))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis (S).reference.val) (hSimple : IsSimpleCut (S).reference.val a)
    (W : ℝ) (hW : ∀ i, physicalLength (ρ.val.hom (a i).deck) ≤ W) :
    let X := (S).moduli (toUnmarkedClass ρ)
    let B := A.model g n X
    let Γ := FN.markedImage ρ
    let m := chosenSourceLift B.surface
    let _ := source_lift_discrete B.surface m
    let _ := source_lift_free B.surface m
    ∃ (b : Fin r → PSLAxis Γ), IsSimpleCut Γ b ∧
      (∀ i, ((b i).deck : PSL2) = ρ.val.hom (a i).deck) ∧
      ∃ (ω : Window B r W) (C : PSL2)
          (hC : (Deck Γ).map (MulAut.conj C).toMonoidHom = Deck (SB.group g n hg X)),
        let ξ := nativeTuple B (hc g n X) m ω
        let D := FiniteCut.MarkedCut.orderedCut m.group ξ
        (∀ i, B.curves.length (ω.val i) = physicalLength (ρ.val.hom (a i).deck)) ∧
        (∀ i, Classes.trace m.group (ξ i) =
          completeLiftedConjugacy Γ (SB.group g n hg X) l m C hC ''
            Classes.trace l.group (prescribedNativeTuple Γ l b i)) ∧
        ((fun z : ℍ => C • z) '' CutTree.cutOpen Γ b = FiniteCut.cutOpen m.group D) ∧
        (∀ (c : Vertex Γ b) (z : ℍ), z ∈ componentRegion Γ b c →
          (fun y : ℍ => C • y) '' closure (componentRegion Γ b c) = FiniteCut.pieceDomain m.group D (C • z) ∧
          (Deck (componentSurface Γ b c)).map (MulAut.conj C).toMonoidHom =
            Deck (cutSurface (SB.group g n hg X) m D (C • z))) ∧
        ∀ j, ∃ d : sourceDeck B.surface,
          let a₀ : PSL2 := (m.equivalence (cuspClassPrimitive m.group (β X j)).val).val
          let b₀ : PSL2 := C * ρ.val.hom ((S).referencePeripheral.generator j) * C⁻¹
          a₀ = d.val * b₀ * d.val⁻¹ ∨ a₀ = d.val * b₀⁻¹ * d.val⁻¹ := by
  dsimp only
  let zero := (J.typeSource g n hg).family.zero
  let ρ₀ : BorderedWP.MarkedRepresentation (S).referencePeripheral (fun _ => 0) :=
    ⟨ρ.val, (zero.admissible_iff ρ.val).mpr ρ.property⟩
  obtain ⟨b, hb, hDeck⟩ := actual_marked_simple_cut_of_original_reference ρ₀ l₀ l a hSimple
  have hDeck' (i : Fin r) : ((b i).deck : PSL2) = ρ.val.hom (a i).deck := congrArg Subtype.val (hDeck i)
  have hLen (i : Fin r) : (b i).period = physicalLength (ρ.val.hom (a i).deck) := by
    rw [← hDeck']
    exact psl_period_eq_translationLength _ (b i).axis (b i).isometry (b i).period
      (b i).period_pos (b i).translates
  obtain ⟨ω, C, hC, hOriginal, hTrace, hOpen, hPiece, hCusp⟩ :=
    actual_marked_sewn_psl_window_transport A hc W₀ hg β hLabels ρ l b hb W
      (fun i => (hLen i).trans_le (hW i))
  exact ⟨b, hb, hDeck', ω, C, hC, (fun i => (hOriginal i).trans (hLen i)), hTrace, hOpen, hPiece, hCusp⟩

/-- Matching unparameterized native traces on every ordered slot identifies
the same literal window in the original ambient model. -/
theorem actualWindow_eq_of_native_trace {X : G.Moduli g n (fun _ => 0)} {W : ℝ}
    (ω₀ ω₁ : Window (A.model g n X) r W)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (h : let _ := source_lift_discrete (A.model g n X).surface l
         let _ := source_lift_free (A.model g n X).surface l
         ∀ i, Classes.trace l.group (nativeTuple (A.model g n X) (hc g n X) l ω₀ i) =
           Classes.trace l.group (nativeTuple (A.model g n X) (hc g n X) l ω₁ i)) :
    ω₀ = ω₁ := by
  let : DiscreteTopology l.group := source_lift_discrete (A.model g n X).surface l
  let : IsCancelSMul l.group ℍ := source_lift_free (A.model g n X).surface l
  apply Subtype.ext
  funext i
  apply (primitiveEquiv (A.model g n X).surface (hc g n X) (A.model g n X).curves l).injective
  exact WP.V5.Stage1.FinitePrimitive.primitive_trace_injective l.group (h i)

end WP.V5.GenuineChildCut
