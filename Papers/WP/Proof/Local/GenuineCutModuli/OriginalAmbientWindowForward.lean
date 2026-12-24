import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientCutDescriptor
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.WeilPetersson.ReferenceActualTopology
import Papers.WP.Proof.External.MulticurveCutIsomorphism

/-! Each marked reference orbit tuple realizes a bona fide original
window and native labelled cut descriptor on the same marked WP sample. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 420000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.MarkedReference WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.Spectral.ActualCuspCountProof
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
local instance ambientForwardDiscrete (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  source_lift_discrete (A.model g n X).surface (L X)
local instance ambientForwardFree (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  source_lift_free (A.model g n X).surface (L X)

variable (X : G.Moduli g n (fun _ => 0))
local notation "B" => A.model g n (X)
local notation "Λ" => SB.group g n hg (X)
local notation "m" => L (X)
local notation "Q" => ((S).sourceCusps (X)).peripheral

/-- The cutoff word orbit is realized in every literal original WP sample
with the same labelled descriptor and the fixed ambient deck marking. -/
theorem exists_original_ambient_window_of_reference_orbit
    (β : ∀ Y : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L Y).group)
    (hLabels : SourceLabelsAgree A hc (g := g) (n := n) β W₀ hg)
    (ρ : @FN.MarkedRepresentation (W₀.typeData g n hg).reference n (W₀.typeData g n hg).referencePeripheral)
    (l : SL2Lift (Deck R)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (a : Fin r → PSLAxis R) (ha : IsSimpleCut R a)
    (f : Deck R ≃* Deck Λ) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hPhysical : ∀ d : Deck R, physicalLength (f d : PSL2) = physicalLength (ρ.val.hom d))
    (hAct : ∀ (d : Deck R) (z : ℍ), F ((d : PSL2) • z) = (f d : PSL2) • F z)
    (hAx : ∀ d : Deck R, IsAxial (f d : PSL2) ↔ IsAxial (d : PSL2))
    (hPeripheral : ∀ j : Fin n, ∃ d : Deck Λ, f ((P).generator j) = (MulAut.conj d) ((Q).generator j))
    (u : MulAction.orbit (MappingClass P M) (fun i => referenceWordClass (a i).deck))
    {W : ℝ} (hW : ∀ i, originalMarkedWordLength ρ (u.val i) ≤ W) :
    ∃ ω : Window B r W,
      originalAmbientWindowReferenceWords B (hc g n (X)) (SB.regularity g n hg (X)) (m) f ω = u.val ∧
      let η := prescribedNativeTuple R l a
      let hη := prescribedNativeTuple_simple_disjoint R l a ha
      Nonempty ((descriptor B (hc g n (X)) (m) (β (X)) ω).Isomorphism
        (cutData l.group η hη.1 hη.2.1 hη.2.2 (actual_reference_native_finite_area (S).reference l)
          (peripheralCuspClassEquiv R l P))) := by
  obtain ⟨k,hk⟩ := u.property
  obtain ⟨α,hα⟩ := Quotient.exists_rep k
  have hαk : mappingClassOf P M α = k := hα
  have hClass (i : Fin r) : referenceWordClass (α.val (a i).deck) = u.val i := by
    rw [← markingClassOf_referenceWordClass M α (a i).deck,hαk]
    exact congrFun hk i
  obtain ⟨hCusp,E,hE,hEAct⟩ := ((M).geometric_mem α.val).mp α.property
  let f' : Deck R ≃* Deck Λ := α.val.trans f
  let F' := E.trans F
  have hF' := original_marking_composition_isotopic E F hE hF
  have hAct' (d : Deck R) (z : ℍ) : F' ((d : PSL2) • z) = (f' d : PSL2) • F' z := by
    change F (E ((d : PSL2) • z)) = (f (α.val d) : PSL2) • F (E z)
    rw [hEAct,hAct]
  have hAx' (i : Fin r) : IsAxial (f' (a i).deck : PSL2) := by
    let d := (a i).deck
    apply (hAx (α.val d)).mpr
    have hAxD : IsAxial (d : PSL2) := ⟨(a i).axis,(a i).isometry,(a i).period,(a i).period_pos,(a i).translates⟩
    have hNe : (d : PSL2) ≠ 1 := axial_ne_one hAxD
    have hNe' : (α.val d : PSL2) ≠ 1 := fun he => hNe (congrArg Subtype.val (α.val.injective ((Subtype.ext he).trans α.val.map_one.symm)))
    have hPar := ((S).markingAction.admissible α (S).referenceMarking).typePreserving (α.val d)
    change IsParabolicPSL (α.val.symm (α.val d) : PSL2) ↔ _ at hPar
    rw [α.val.symm_apply_apply] at hPar
    have hp := parabolic_iff_not_axial_of_deck R _ d.property hNe
    have hp' := parabolic_iff_not_axial_of_deck R _ (α.val d).property hNe'
    exact not_iff_not.mp (hp'.symm.trans (hPar.symm.trans hp)) |>.mpr hAxD
  have hPeripheral' (j : Fin n) : ∃ d : Deck Λ, f' ((P).generator j) = (MulAut.conj d) ((Q).generator j) := by
    obtain ⟨d,hd⟩ := hCusp j
    obtain ⟨e,he⟩ := hPeripheral j
    let q : Deck Λ := (Q).generator j
    have he₀ : f ((P).generator j) = e*q*e⁻¹ := he
    refine ⟨f d*e,?_⟩
    change f (α.val ((P).generator j)) = (f d*e)*q*(f d*e)⁻¹
    rw [hd,map_mul,map_mul,map_inv,he₀]
    group
  obtain ⟨b,hWord,hb⟩ := exists_geometrically_transported_simple_axes R Λ a ha f' F' hAct' hAx'
  have hPeriod (i : Fin r) : (b i).period = originalMarkedWordLength ρ (u.val i) := by
    let q : Deck R := α.val (a i).deck
    have hp : (b i).period = physicalLength ((b i).deck : PSL2) :=
      psl_period_eq_translationLength ((b i).deck : PSL2) (b i).axis (b i).isometry
        (b i).period (b i).period_pos (b i).translates
    have hDeck : ((b i).deck : PSL2) = (f q : PSL2) := congrArg (fun d : Deck Λ => (d : PSL2)) (hWord i)
    have hLen : physicalLength (f q : PSL2) = physicalLength (ρ.val.hom q) :=
      hPhysical q
    have hClassLen : physicalLength (ρ.val.hom q) = originalMarkedWordLength ρ (u.val i) :=
      congrArg (originalMarkedWordLength ρ) (hClass i)
    exact hp.trans ((congrArg physicalLength hDeck).trans (hLen.trans hClassLen))
  obtain ⟨ω,hω,_⟩ := original_ambient_window_existsUnique_from_axes B (hc g n (X))
    (SB.regularity g n hg (X)) (m) b hb (fun i => (hPeriod i).trans_le (hW i))
  refine ⟨ω,?_,?_⟩
  · funext i
    have hSide (i : Fin r) := congrFun hω i
    change (transportedReferenceWordEquiv f).symm
      (referenceWordClass (nativeReferencePSLAxis Λ (m) (nativeTuple B (hc g n (X)) (m) ω i)).deck) = u.val i
    have hNat : referenceWordClass (nativeReferencePSLAxis Λ (m) (prescribedNativeTuple Λ (m) b i)).deck =
        referenceWordClass (b i).deck := original_referenceWordClass_native_axis Λ (m) (b i)
    have hRaw : referenceWordClass (nativeReferencePSLAxis Λ (m) (nativeTuple B (hc g n (X)) (m) ω i)).deck =
        referenceWordClass (b i).deck :=
      (congrArg (fun c : Classes.Primitive (m).group =>
        referenceWordClass (nativeReferencePSLAxis Λ (m) c).deck) (hSide i)).trans hNat
    refine (congrArg (transportedReferenceWordEquiv f).symm hRaw).trans ?_
    have hEq := congrArg (fun d : Deck Λ => (transportedReferenceWordEquiv f).symm (referenceWordClass d)) (hWord i)
    refine hEq.trans ?_
    change referenceWordClass (f.symm (f (α.val (a i).deck))) = _
    rw [f.symm_apply_apply]
    exact hClass i
  · have hIso := nonempty_original_ambient_native_descriptor_isomorphism A hc W₀ hg (X) β hLabels
      l a ha b hb f' hWord F' hF' hAct' hPeripheral'
    have hDesc := original_ambient_descriptor_eq_of_nativeTuple A hc hg (X) β ω b hb hω
    rw [hDesc]
    exact hIso.map MulticurveCutData.Isomorphism.symm

end WP.V5.GenuineChildCut
