import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientMarkingAction
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientFixedReferenceWindow
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceFibre

/-! Each translate of an ordered reference tuple names the same actual
physical window as the fixed tuple on the inversely re-marked surface. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.CoreMarking
open WP.V5.Local.FN WP.V5.Local.WPSource WP.V5.Local.BasedCarrier WP.V5.Local.CutTree WP.V5.Local.WordMinimum
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local instance originalOrderedWindowAction : MulAction K (MarkedClass P) := (S).markingAction.action

variable (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n X
local notation "Λ" => SB.group g n hg X
local notation "m" => chosenSourceLift (B).surface
local notation "reg" => SB.regularity g n hg X
local notation "complete" => hc g n X
local instance originalWindowDiscrete : DiscreteTopology (m).group := source_lift_discrete (B).surface (m)
local instance originalWindowFree : IsCancelSMul (m).group ℍ := source_lift_free (B).surface (m)

/-- The actual window reads exactly the indicated deck words back through
the fixed marking. Replacing the native axis representative retains its
primitive conjugacy class up to inversion. -/
theorem original_ambient_window_reference_words_of_axes
    (f : Deck R ≃* Deck Λ) (b : Fin r → PSLAxis Λ)
    {W : ℝ} (ω : Window (B) r W)
    (hNative : nativeTuple (B) complete (m) ω = prescribedNativeTuple Λ (m) b) :
    originalAmbientWindowReferenceWords (B) complete reg (m) f ω =
      fun i => referenceWordClass (f.symm (b i).deck) := by
  funext i
  unfold originalAmbientWindowReferenceWords
  rw [hNative]
  change (transportedReferenceWordEquiv f).symm
    (referenceWordClass (nativeReferencePSLAxis Λ (m)
      (Classes.classOf (m).group (nativePrimitiveAxis Λ (m) (b i)))).deck) = _
  rw [original_referenceWordClass_native_axis]
  rfl

/-- Inverse re-marking and ambient word transport give exactly the same
literal ordered physical window, with the same cutoff and lengths. -/
theorem exists_original_ambient_ordered_window_of_inverse_marking
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (hX : (S).moduli (FN.toUnmarkedClass ρ) = X)
    (T : PSL2) (f : Deck R ≃* Deck Λ)
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hRead : ∀ d, (f d : PSL2) = T * ρ.val.hom d * T⁻¹)
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hPeripheral : ∀ j, ∃ d : Deck Λ,
      f ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹)
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (k : (M).geometricAut) {W : ℝ}
    (hBound : ∀ i, originalMarkedWordLength ρ
      (mappingClassOf P M k • referenceWordClass (a i).deck) ≤ W) :
    let f' := k.val.trans f
    ∃ (ρ' : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
      (F' : ℍ ≃ₜ ℍ) (b : Fin r → PSLAxis Λ) (_hb : IsSimpleCut Λ b) (ω : Window (B) r W),
      FN.toMarkedClass ρ' = (mappingClassOf P M k)⁻¹ • FN.toMarkedClass ρ ∧
      (S).moduli (FN.toUnmarkedClass ρ') = X ∧ IsotopicToIdentity F' ∧
      (∀ d, (f' d : PSL2) = T * ρ'.val.hom d * T⁻¹) ∧
      (∀ (d : Deck R) (z : ℍ), F' ((d : PSL2) • z) = (f' d : PSL2) • F' z) ∧
      (∀ j, ∃ d : Deck Λ, f' ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹) ∧
      (∀ i, (b i).deck = f' (a i).deck) ∧
      nativeTuple (B) complete (m) ω = prescribedNativeTuple Λ (m) b ∧
      (∀ i, (B).curves.length (ω.val i) = physicalLength (ρ'.val.hom (a i).deck)) ∧
      originalAmbientWindowReferenceWords (B) complete reg (m) f ω =
        fun i => mappingClassOf P M k • referenceWordClass (a i).deck := by
  obtain ⟨ρ',F',hMove,hX',hF',hRead',hAct',hAx',hPeriph'⟩ :=
    original_ambient_inverse_marking_action A hc W₀ hg X ρ hX T f F hF hRead hAct hPeripheral k
  let f' := k.val.trans f
  have hLen (d : Deck R) : physicalLength (f' d : PSL2) = physicalLength (ρ'.val.hom d) := by
    rw [hRead',physicalLength_conjugate]
  have hW (i : Fin r) : physicalLength (ρ'.val.hom (a i).deck) ≤ W := by
    rw [← hLen, show f' (a i).deck = f (k.val (a i).deck) from rfl, hRead, physicalLength_conjugate]
    have h := hBound i
    rw [markingClassOf_referenceWordClass] at h
    exact h
  obtain ⟨b,hb,ω,hWord,hNative,hLength⟩ := exists_original_ambient_fixed_reference_window A hc W₀ hg X
    ρ' a ha f' F' hAct' hAx' hLen hW
  refine ⟨ρ',F',b,hb,ω,hMove,hX',hF',hRead',hAct',hPeriph',hWord,hNative,hLength,?_⟩
  rw [original_ambient_window_reference_words_of_axes A hc W₀ hg X f b ω hNative]
  funext i
  rw [hWord,show f' (a i).deck = f (k.val (a i).deck) from rfl,f.symm_apply_apply,
    markingClassOf_referenceWordClass]

end WP.V5.GenuineChildCut
