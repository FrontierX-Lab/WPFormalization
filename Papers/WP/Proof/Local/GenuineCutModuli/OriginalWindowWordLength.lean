import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding

/-! Evaluation of each recorded original word in its fixed ambient marking
returns the literal physical period of the same original ordered window. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 590000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CoreMarking WP.V5.Local.BasedCarrier WP.V5.Local.CutTree
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.MarkedCut WP.Geometry.HyperbolicCusps

universe u v w

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n r : ℕ} (hg : Stable g n)
  (X : G.Moduli g n (fun _ => 0))

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "B" => A.model g n X
local notation "m" => chosenSourceLift (B).surface
local notation "Λ" => SB.group g n hg X
local notation "reg" => SB.regularity g n hg X
local notation "complete" => hc g n X
local instance originalWindowWordDiscrete : DiscreteTopology (m).group := source_lift_discrete (B).surface (m)
local instance originalWindowWordFree : IsCancelSMul (m).group ℍ := source_lift_free (B).surface (m)

/-- This evaluation works for any compatible fixed geometric marking,
including the markings chosen simultaneously with an actual window fibre. -/
theorem original_ambient_window_word_length
    (ρ : @FN.MarkedRepresentation (S).reference n (P))
    (f : Deck R ≃* Deck Λ) (T : PSL2)
    (hRead : ∀ d, (f d : PSL2) = T * ρ.val.hom d * T⁻¹)
    {W : ℝ} (ω : Window (B) r W) (i : Fin r) :
    originalMarkedWordLength ρ (originalAmbientWindowReferenceWords (B) complete reg (m) f ω i) =
      (B).curves.length (ω.val i) := by
  let e := nativeReferencePSLAxis Λ (m) (nativeTuple (B) complete (m) ω i)
  have hLen : physicalLength ((e.deck : Deck Λ) : PSL2) =
      physicalLength (ρ.val.hom (f.symm e.deck)) := by
    rw [← physicalLength_conjugate (ρ.val.hom (f.symm e.deck)) T,← hRead (f.symm e.deck),
      f.apply_symm_apply]
  change physicalLength (ρ.val.hom (f.symm e.deck)) = _
  rw [← hLen]
  exact (psl_period_eq_translationLength (e.deck : PSL2) e.axis e.isometry e.period e.period_pos e.translates).symm.trans
    (primitiveEquiv_length (B).surface complete (B).curves (m) (ω.val i))

end WP.V5.GenuineChildCut
