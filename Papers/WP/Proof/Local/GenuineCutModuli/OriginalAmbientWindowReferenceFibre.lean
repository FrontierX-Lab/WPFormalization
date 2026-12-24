import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowBackward
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowForward

/-! The original actual ordered-window fibre is exactly the truncation of
the reference marking-class tuple orbit in the original physical lengths. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.BasedCarrier WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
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
local notation "L" X => chosenSourceLift (A.model g n X).surface
local instance ambientFibreDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientFibreFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

local notation "B" X => A.model g n (X)
local notation "Λ" X => SB.group g n hg (X)
local notation "m" X => L (X)

local notation "D₀[" l "," a "," ha "]" =>
  cutData (l).group (prescribedNativeTuple R l a)
    (prescribedNativeTuple_simple_disjoint R l a ha).1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.1
    (prescribedNativeTuple_simple_disjoint R l a ha).2.2
    (actual_reference_native_finite_area (S).reference l) (peripheralCuspClassEquiv R l P)

/-- For each original marked sample, the actual ordered original windows
of the prescribed descriptor are exactly its distinct truncated reference
orbit words. This identification reads the same physical length in every
ordered slot and retains all windows even at points with isometries. -/
theorem exists_original_ambient_window_reference_fibre_with_marking
    (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (hX : (S).moduli (toUnmarkedClass ρ) = X)
    (W : ℝ) :
    let Windows := {ω : Window (B X) r W // Nonempty ((descriptor (B X) (hc g n (X)) (m X) (β (X)) ω).Isomorphism D₀[l,a,ha])}
    let Words := {w : MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck) //
      ∀ i : Fin r, originalMarkedWordLength ρ (w.val i) ≤ W}
    ∃ (T : PSL2) (f : Deck R ≃* Deck (Λ X)) (F : ℍ ≃ₜ ℍ) (E : Windows ≃ Words),
      IsotopicToIdentity F ∧
      (∀ d : Deck R, (f d : PSL2) = T * ρ.val.hom d * T⁻¹) ∧
      (∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z) ∧
      (∀ d : Deck R, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2)) ∧
      (∀ j : Fin n, ∃ d : Deck (Λ X),
        f ((P).generator j) = d * ((S).sourceCusps X).peripheral.generator j * d⁻¹) ∧
      (∀ ω, (E ω).val.val = originalAmbientWindowReferenceWords (B X) (hc g n (X)) (SB.regularity g n hg (X)) (m X) f ω.val) ∧
      ∀ ω (i : Fin r), originalMarkedWordLength ρ ((E ω).val.val i) = (B X).curves.length (ω.val.val i) := by
  subst X
  dsimp only
  let X := (S).moduli (toUnmarkedClass ρ)
  let Windows := {ω : Window (B X) r W // Nonempty ((descriptor (B X) (hc g n (X)) (m X) (β (X)) ω).Isomorphism D₀[l,a,ha])}
  let Words := {w : MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck) //
    ∀ i : Fin r, originalMarkedWordLength ρ (w.val i) ≤ W}
  obtain ⟨T,f,F,hF,hRead,hAct,hAx,hPeripheral⟩ := exists_original_ambient_deck_marking A hc W₀ hg ρ
  have hPhysical (d : Deck R) : physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d) := by
    rw [hRead,physicalLength_conjugate]
  let word := originalAmbientWindowReferenceWords (B X) (hc g n (X)) (SB.regularity g n hg (X)) (m X) f (r := r) (W := W)
  have hReadout (ω : Windows) :
      word ω.val ∈ MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck) ∧
      ∀ i : Fin r, originalMarkedWordLength ρ (word ω.val i) = (B X).curves.length (ω.val.val i) := by
    obtain ⟨c,hc₀,hWords,hLen,⟨hIso⟩⟩ := original_ambient_window_pullback_in_fixed_marking A hc W₀ hg (X) β hLabels ρ l
      f F hF hPhysical hAct hAx hPeripheral ω.val
    obtain ⟨hShape⟩ := ω.property
    obtain ⟨k,hOrbit⟩ := original_reference_tuples_same_orbit_of_native_cut_isomorphism W₀ S l a c ha hc₀
      (hIso.trans hShape).symm
    exact ⟨⟨k,funext fun i => (hOrbit i).trans (hWords i).symm⟩,hLen⟩
  let p (ω : Windows) : Words :=
    ⟨⟨word ω.val,(hReadout ω).1⟩,fun i => ((hReadout ω).2 i).trans_le (ω.val.property.2.2.2 i)⟩
  have hInject : Injective p := by
    intro u v e
    apply Subtype.ext
    apply originalAmbientWindowReferenceWords_injective (B X) (hc g n (X)) (SB.regularity g n hg (X)) (m X) f
    exact congrArg (fun q : Words => q.val.val) e
  have hOnto : Surjective p := by
    intro u
    obtain ⟨ω,hω,hShape⟩ := exists_original_ambient_window_of_reference_orbit A hc W₀ hg (X) β hLabels ρ l a ha
      f F hF hPhysical hAct hAx hPeripheral u.val u.property
    exact ⟨⟨ω,hShape⟩,Subtype.ext (Subtype.ext hω)⟩
  exact ⟨T,f,F,Equiv.ofBijective p ⟨hInject,hOnto⟩,hF,hRead,hAct,hAx,hPeripheral,fun _ => rfl,fun ω i => (hReadout ω).2 i⟩

/-- For each original marked sample, the actual ordered original windows
of the prescribed descriptor are exactly its distinct truncated reference
orbit words. This identification reads the same physical length in every
ordered slot and retains all windows even at points with isometries. -/
theorem exists_original_ambient_window_reference_fibre_equiv
    (X : G.Moduli g n (fun _ => 0))
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (hX : (S).moduli (toUnmarkedClass ρ) = X)
    (W : ℝ) :
    let Windows := {ω : Window (B X) r W // Nonempty ((descriptor (B X) (hc g n (X)) (m X) (β (X)) ω).Isomorphism D₀[l,a,ha])}
    let Words := {w : MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck) //
      ∀ i : Fin r, originalMarkedWordLength ρ (w.val i) ≤ W}
    ∃ (f : Deck R ≃* Deck (Λ X)) (E : Windows ≃ Words),
      (∀ ω, (E ω).val.val = originalAmbientWindowReferenceWords (B X) (hc g n (X)) (SB.regularity g n hg (X)) (m X) f ω.val) ∧
      ∀ ω (i : Fin r), originalMarkedWordLength ρ ((E ω).val.val i) = (B X).curves.length (ω.val.val i) := by
  obtain ⟨_,f,_,E,_,_,_,_,_,hWord,hLength⟩ :=
    exists_original_ambient_window_reference_fibre_with_marking A hc W₀ hg X l a ha β hLabels ρ hX W
  exact ⟨f,E,hWord,hLength⟩

end WP.V5.GenuineChildCut
