import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderProbability
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsMeasurable

/-! Read the conditional (K.11) event from the existing Borel native
physical-good predicate on the same actual marked WP chart. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.WordGraphBorel
open scoped Classical UpperHalfPlane MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2*k ≤ n)
  (F : ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn)

/-- If the marked chart supplies Borel native cuff representatives on the
same source, its actual rejected event is Borel. The probability bound
itself already holds for the outer measure, without the Borel readout. -/
theorem fixedBorderBadPantsEvent_measurable_of_marked_readout
    (s : PositiveOldLengths k) (τ : MarkedTwists s)
    (S R : ℝ) (hs : ∀ i, s.val i ≤ S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
    (hRead : let goodType : Stable g n := by unfold Stable; omega
      ∀ i : Fin k, ∃ a : G.Moduli g (n-k) (markedComplementLengths hn s) → PSL2,
        Measurable (fun Y => (B0.group g n goodType (F.glue s τ Y).1,a Y)) ∧
        ∀ Y, let p := F.glue s τ Y
          ∃ ha : IsPrimitiveIn (B0.group g n goodType p.1).val.group (a Y) ∧ IsAxial (a Y),
            originalCurveOfNative AC goodType p.1 B0 (l p.1) ⟨a Y,ha⟩ = p.2.val i) :
    MeasurableSet (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) := by
  let st : Stable g n := by unfold Stable; omega
  dsimp only at hRead
  choose a hMeas hRep using hRead
  let Y0 := G.Moduli g (n-k) (markedComplementLengths hn s)
  let p := F.glue s τ
  let M (i : Fin k) : Y0 → SurfaceGroup × PSL2 := fun Y => (B0.group g n st (p Y).1,a i Y)
  have hEq : fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l =
      ⋃ i : Fin k, (M i ⁻¹' nativeGoodPantsEvent S R univ)ᶜ := by
    ext Y
    let x := p Y
    let hLength (j : Fin k) : H.length (x.2.val j) ≤ S := ((F.physical s τ Y).1 j).trans_le (hs j)
    let p₀ := fixedBorderOrderedTuple o x (by omega) S hLength
    have hG (i : Fin k) : originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) x.1 S (l x.1) R
        ⟨p₀.val.val i,p₀.val.property.2 i⟩ ↔ M i Y ∈ nativeGoodPantsEvent S R univ := by
      obtain ⟨ha,hRep₀⟩ := hRep i Y
      have he := nativeGoodPantsEvent_iff_original AC Cuts st (by omega) x.1 B0 (l x.1) S R univ (a i Y)
      constructor
      · intro hGood
        apply he.mpr
        refine ⟨ha,?_⟩
        rw [hRep₀]
        change p₀.val.val i ∈ _
        exact (mem_originalMovingGoodBin AC Cuts (by omega) x.1 S (l x.1) R univ (p₀.val.val i)).mpr
          ⟨mem_univ _,p₀.val.property.2 i,hGood⟩
      · intro hNative
        obtain ⟨ha',hGood⟩ := he.mp hNative
        have hRep' : originalCurveOfNative AC st x.1 B0 (l x.1) ⟨a i Y,ha'⟩ = p₀.val.val i := hRep₀
        rw [hRep'] at hGood
        exact ((mem_originalMovingGoodBin AC Cuts (by omega) x.1 S (l x.1) R univ _).mp hGood).2.2
    change (∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) x.1 S (l x.1) R
      ⟨p₀.val.val i,p₀.val.property.2 i⟩) ↔ _
    simp only [mem_iUnion,mem_compl_iff,mem_preimage, hG]
  rw [hEq]
  exact MeasurableSet.iUnion fun i => ((hMeas i) (measurableSet_nativeGoodPantsEvent S R univ MeasurableSet.univ)).compl

end WP.V5.Stage1.LiteralCutTransplant
