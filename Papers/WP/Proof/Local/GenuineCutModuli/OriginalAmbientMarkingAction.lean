import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkingAmbientBinding
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceCoverLengths

/-! Re-marking an original ambient surface uses the same metric model and
the literal composite deck marking on its fixed coherent lift. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 940000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.BasedCarrier WP.V5.Local.CutTree
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB) {g n : ℕ} (hg : Stable g n)

local notation "S" => W₀.typeData g n hg
local notation "R" => (S).reference.val
local notation "P" => (S).referencePeripheral
local notation "M" => (S).markingGroup
local notation "K" => MappingClass P M
local instance originalRemarkingAction : MulAction K (MarkedClass P) := (S).markingAction.action

/-- The inverse mapping-class translate has the same original ambient
point, and its actual based marking is the composite by the prescribed
reference automorphism. -/
theorem original_ambient_inverse_marking_action
    (X : G.Moduli g n (fun _ => 0))
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (hX : (S).moduli (FN.toUnmarkedClass ρ) = X)
    (T : PSL2) (f : Deck R ≃* Deck (SB.group g n hg X))
    (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hRead : ∀ d, (f d : PSL2) = T * ρ.val.hom d * T⁻¹)
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hPeripheral : ∀ j, ∃ d : Deck (SB.group g n hg X),
      f ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹)
    (a : (M).geometricAut) :
    let f' := a.val.trans f
    ∃ (ρ' : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
      (F' : ℍ ≃ₜ ℍ),
      FN.toMarkedClass ρ' = (mappingClassOf P M a)⁻¹ • FN.toMarkedClass ρ ∧
      (S).moduli (FN.toUnmarkedClass ρ') = X ∧ IsotopicToIdentity F' ∧
      (∀ d, (f' d : PSL2) = T * ρ'.val.hom d * T⁻¹) ∧
      (∀ (d : Deck R) (z : ℍ), F' ((d : PSL2) • z) = (f' d : PSL2) • F' z) ∧
      (∀ d, IsAxial (f' d : PSL2) ↔ IsAxial (d : PSL2)) ∧
      ∀ j, ∃ d : Deck (SB.group g n hg X),
        f' ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹ := by
  let ρ' : FN.MarkedRepresentation P :=
    ⟨precompose P a⁻¹ ρ, (S).markingAction.admissible a⁻¹ ρ⟩
  let f' := a.val.trans f
  have hρ' (d : Deck R) : ρ'.val.hom d = ρ.val.hom (a.val d) := rfl
  have hMove : FN.toMarkedClass ρ' = (mappingClassOf P M a)⁻¹ • FN.toMarkedClass ρ := by
    rw [← map_inv]
    exact ((S).markingAction.on_representatives a⁻¹ ρ).symm
  have hForget : forgetMarking P (FN.toMarkedClass ρ) = forgetMarking P (FN.toMarkedClass ρ') :=
    ((S).markingAction.orbit_fibres _ _).mpr ⟨(mappingClassOf P M a)⁻¹,hMove.symm⟩
  have hX' : (S).moduli (FN.toUnmarkedClass ρ') = X := (congrArg (S).moduli hForget.symm).trans hX
  obtain ⟨hPeriph, F₀, hF₀, hAction₀⟩ := ((M).geometric_mem a.val).mp a.property
  let F' := F₀.trans F
  have hWord (d : Deck R) : (f' d : PSL2) = T * ρ'.val.hom d * T⁻¹ := by
    rw [hρ']
    exact hRead (a.val d)
  refine ⟨ρ',F',hMove,hX',original_marking_composition_isotopic F₀ F hF₀ hF,hWord,?_,?_,?_⟩
  · intro d z
    change F (F₀ ((d : PSL2) • z)) = (f (a.val d) : PSL2) • F (F₀ z)
    rw [hAction₀,hAct]
  · intro d
    rw [hWord,WP.V5.Local.SupportConjugation.isAxial_conjugate_iff]
    exact originalMarkedCofiniteDeckEquiv_axial ρ' d
  · intro j
    obtain ⟨b,hb⟩ := hPeriph j
    obtain ⟨d,hd⟩ := hPeripheral j
    refine ⟨f b * d,?_⟩
    change f (a.val ((P).generator j)) = _
    rw [hb,map_mul,map_mul,map_inv,hd]
    group
end WP.V5.GenuineChildCut
