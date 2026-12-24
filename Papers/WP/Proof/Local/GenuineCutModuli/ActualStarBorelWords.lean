import Papers.WP.Proof.Local.GenuineCutModuli.ActualStarBorelAction

/-! A simultaneous family of Borel words on the original groups for every marked point. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.GenuineChildCut

open WP.RandomGeometry WP.V5.SourceCuspLabels
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.Statements WP.V5.Local.CosetUnfolding WP.V5.Local.CutNielsen WP.V5.Local.CutTree
open WP.V5.Local.BorderedSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.V5.Stage1.TrueCutRecording WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps

universe u v w z



variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} {g n : ℕ} (hg : Stable g n)
  (W : ClassicalWPSource SB)

local notation "S" => W.typeData g n hg
local notation "X" => MarkedClass (S).referencePeripheral
local notation "P" => (S).referencePeripheral
local notation "R" => (S).reference.val
local notation "Q" => G.Moduli g n (fun _ => 0)
local notation "Λ" z:max => SB.group g n hg ((S).q z)

open WP.V5.Local.BasedCarrier

theorem marked_borel_ambient_words
    (σ : Q → FN.MarkedRepresentation P) (hσ : Measurable σ)
    (h : ∀ q, (S).moduli (FN.toUnmarkedClass (σ q)) = q ∧
      ∃ d : Deck R ≃* Deck (SB.group g n hg q), (∀ a, (d a : PSL2) = (σ q).val.hom a) ∧
        ∀ j, d ((P).generator j) = (((S).sourceCusps q).peripheral.generator j)) :
    ∃ d : ∀ z : X, Deck R ≃* Deck (Λ z),
      (∀ a, Measurable (fun z => (d z a : PSL2))) ∧
      ∀ z, ∃ (ρ : FN.MarkedRepresentation P) (F : ℍ ≃ₜ ℍ),
        FN.toMarkedClass ρ = z ∧ IsotopicToIdentity F ∧
        (∀ a, (d z a : PSL2) = ρ.val.hom a) ∧
        (∀ (a : Deck R) (t : ℍ), F ((a : PSL2) • t) = (d z a : PSL2) • F t) ∧
        (∀ a, IsAxial (d z a : PSL2) ↔ IsAxial (a : PSL2)) ∧
        ∀ j, ∃ b : Deck (Λ z), d z ((P).generator j) =
          b * ((S).sourceCusps ((S).q z)).peripheral.generator j * b⁻¹ := by
  choose d hd hp using fun q => (h q).2
  obtain ⟨k,hk,hm⟩ := marked_borel_reference_choice (S) σ hσ fun q => (h q).1
  refine ⟨fun z => (k z).val.trans (d ((S).q z)),?_,?_⟩
  · intro a
    exact (show (fun z : X => (((k z).val.trans (d ((S).q z))) a : PSL2)) =
        (fun z => (σ ((S).q z)).val.hom ((k z).val a)) from
        funext (fun z => hd _ _)).symm ▸ hm a
  intro z
  let q := (S).q z
  obtain ⟨F,hF,hAct⟩ := (σ q).property.marking
  obtain ⟨ρ',F',hz,_,hF',hread,hact,ha,hper⟩ :=
    original_ambient_inverse_marking_action A hc W hg q (σ q) (h q).1 1 (d q) F hF
      (fun a => by simpa using hd q a)
      (fun a t => by rw [hd]; exact hAct a t)
      (fun j => ⟨1,(hp q j).trans (by simp only [one_mul,inv_one,mul_one])⟩) (k z)
  refine ⟨ρ',F',hz.trans (hk z),hF',?_,hact,ha,hper⟩
  intro a
  simpa only [one_mul,inv_one,mul_one] using hread a

end WP.V5.GenuineChildCut
