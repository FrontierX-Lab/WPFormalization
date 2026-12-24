import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.OriginalGoodPantsMeasurable
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeModelMean

/-! The original full and good moving counts share the exact closed waist
cutoff and the same physical radius R + ℓ + 1. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open WP.V5.Spectral.HeckeScalarProof WP.V5.Critical.DisjointPants
open WP.V5.Stage1.LocalizedLowerCount WP.V5.Stage1.PantsTrimming

/-- The good count on the original WP moduli space uses the same candidate
set as the exact full model count. On that set, goodness is the actual
embedded funnel and strict separation at the printed radius. -/
theorem original_moving_good_and_full_counts
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {T : MulticurveTopology.{u,v,w,z} G H}
    (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
    (W : SourceBundle A AC.complete_domain)
    {g n : ℕ} (hs : WP.Stable g n) (hg : 1 ≤ g)
    (l : (X : G.Moduli g n (fun _ => 0)) → SL2Lift (sourceDeck (A.model g n X).surface))
    (a c R ℓ : ℝ) (ha : 0 < a) (hc : 0 < c) (ht : a*c^2 < 1/4)
    (hR : 1 ≤ R) (hℓ : 0 ≤ ℓ) :
    let S := edgeWaistCutoff a c
    let r := R + ℓ + 1
    let Full (X : G.Moduli g n (fun _ => 0)) := H.shortPlanar X 2 S
    let Good (X : G.Moduli g n (fun _ => 0)) :=
      originalMovingGoodBin AC Cuts hg X S (l X) r (Icc 0 S)
    0 < S ∧ heckeDeficit (2 * Real.cosh (S / 4)) = a*c^2 ∧
    Measurable (fun X => (Good X).card) ∧
    ∀ X : G.Moduli g n (fun _ => 0),
      (Full X).card = pantsEnergyCount H X (1/4-a*c^2) ∧
      (∀ γ : H.Primitive g n X, γ ∈ Good X ↔
        ∃ hγ : γ ∈ Full X, originalMovingPantsGood AC Cuts hg X S (l X) r ⟨γ,hγ⟩) ∧
      ∀ γ ∈ Good X, ∀ β ∈ Good X, γ ≠ β → T.disjoint γ β := by
  intro S r Full Good
  have hCut := actual_waist_threshold_exact a c ha hc ht
  have hr : 0 ≤ r := by dsimp [r]; linarith
  refine ⟨hCut.1,hCut.2,measurable_originalMovingGoodBin_card AC Cuts hs hg W l S r _
    measurableSet_Icc,?_⟩
  intro X
  have hChar (γ : H.Primitive g n X) : γ ∈ Good X ↔
      ∃ hγ : γ ∈ Full X, originalMovingPantsGood AC Cuts hg X S (l X) r ⟨γ,hγ⟩ := by
    change γ ∈ originalMovingGoodBin AC Cuts hg X S (l X) r (Icc 0 S) ↔ _
    rw [mem_originalMovingGoodBin]
    constructor
    · exact And.right
    · rintro ⟨hγ,hGood⟩
      have hLength := ((H.mem_shortPlanar X 2 S γ).mp hγ).1
      exact ⟨⟨(H.length_pos γ).le,hLength⟩,hγ,hGood⟩
  refine ⟨?_,hChar,?_⟩
  · change (H.shortPlanar X 2 S).card = _
    rw [pantsEnergyCount_eq_prefix H X _ _ (moving_edge_model_energy_iff_cutoff a c ha hc ht),
      HyperbolicCurveGeometry.pantsCount,H.planarCount_eq_card]
  · intro γ hγ β hβ hne
    obtain ⟨hγFull,hγGood⟩ := (hChar γ).mp hγ
    obtain ⟨hβFull,_⟩ := (hChar β).mp hβ
    exact originalMovingPantsGood_disjoint AC Cuts hg X S (l X) r hr
      ⟨γ,hγFull⟩ ⟨β,hβFull⟩ hγGood hne

end WP.V5.Stage1.LiteralCutTransplant
