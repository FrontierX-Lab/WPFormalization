import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPSimultaneousOrbitLaw

/-! Simultaneous control of all rejected gluings over the same fixed WP complement. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Critical.DisjointPants
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

open WP.V5.Stage1.OriginalIntersections

open WP.V5.GenuineChildCut WP.V5.Local.BasedCarrier WP.V5.Local.WordMinimum
open WP.V5.Stage1.MovingEdgeBoundaryCost WP.V5.Stage1.TrueCutExpectation

variable {Ψ : PsiTheory} (I : IntersectionRealization.{0} Ψ)
  (hI : ∀ (g n : ℕ) (L : Fin n → ℝ), Stable g n → (∀ i, 0 ≤ L i) →
    let D := I.classes g n
    (actualWPModuliMeasure g n L univ).toReal =
      D.integral ((D.wpClass + ∑ i, (L i ^ 2 / 2) • D.psi i) ^ dimension g n) /
        (dimension g n).factorial)

local notation "W₀" => actualCanonicalPositiveWPSource I hI
local notation "T₀" => actualCanonicalWPMulticurveTopology I hI
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I hI
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I hI
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I hI

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I hI
local notation "J₀" => actualCanonicalWPCuts I hI

open WP.V5.Stage1.CoherentLift

local notation "RG₀" => actualCanonicalWPRestriction I hI

open Filter
open scoped _root_.Topology
open private badRelativeOrbits complete_bad_relative_orbit_integral_bound from
  Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderProbability

def physicalRejection {g n k : ℕ} (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g)
    (p : FixedBorderPantsPoint o) (S R : ℝ) (l : SL2Lift (sourceDeck ((A).model g n p.1).surface))
    (hx : ∀ j, (H).length (p.2.val j) ≤ S) : Prop :=
  let p₀ := fixedBorderOrderedTuple o p (by omega) S hx
  ∃ i, ¬ originalMovingPantsGood (AC) (J₀) (by omega : 1 ≤ g) p.1 S l R
    ⟨p₀.val.val i,p₀.val.property.2 i⟩

set_option maxHeartbeats 2200000 in
-- Use the same count at all twists.
theorem canonical_wp_rejection_cover
    {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (hk : 1 ≤ k) (s : PositiveOldLengths k) (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) :
    let hr : k ≤ n-k := by omega
    let L := 4*(S+(2*R+1))
    ∃ U : Set ((G₀).Moduli g (n-k) (markedComplementLengths hn s)), MeasurableSet U ∧
      (∀ Y p, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p →
        ∀ l hx, physicalRejection I hI o hg p S R l hx → Y ∈ U) ∧
      markedComplementWP hn s U ≤
        ∑ ν ∈ Finset.Icc (1:ℕ) 2, ∑ j : Fin k, ∑ a ∈ badRelativeOrbits (T:=T₀) g (n-k) ν k hr j,
          conditionalComplementOrbitIntegral (T₀) a hr s.val L := by
  classical
  intro hr L
  let Y₀ := (G₀).Moduli g (n-k) (markedComplementLengths hn s)
  have hM (ν : ℕ) (a : (T₀).Orbit g (n-k) ν) :
      ∃ M : Y₀ → ℝ≥0∞, Measurable M ∧ (1 ≤ ν →
        (∫⁻ Y, M Y ∂markedComplementWP hn s) =
            conditionalComplementOrbitIntegral (T₀) a hr s.val L ∧
          ∀ Y p, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p →
            fixedBorderOrbitSimplexCount (AC) (J₀) o hn p a L = M Y) := by
    by_cases hν : 1 ≤ ν
    · obtain ⟨M,hm,he⟩ := canonical_wp_simultaneous_orbit_law I hI D o hg hn hk s a hν L
      exact ⟨M,hm,fun _ => he⟩
    · exact ⟨fun _ => 0,measurable_const,fun h => (hν h).elim⟩
  choose M hm hM' using hM
  let Z (ν : ℕ) (j : Fin k) (Y : Y₀) :=
    ∑ a ∈ badRelativeOrbits (T:=T₀) g (n-k) ν k hr j, M ν a Y
  let V ν Y := ∑ j : Fin k, Z ν j Y
  let W Y := ∑ ν ∈ Finset.Icc (1:ℕ) 2, V ν Y
  have hZ (ν : ℕ) (j : Fin k) : Measurable (Z ν j) := Finset.measurable_sum _ (fun a _ => hm ν a)
  have hV (ν : ℕ) : Measurable (V ν) := Finset.measurable_sum _ (fun j _ => hZ ν j)
  have hW : Measurable W := Finset.measurable_sum _ (fun ν _ => hV ν)
  refine ⟨{Y | 1 ≤ W Y},measurableSet_le measurable_const hW,?_,?_⟩
  · intro Y p hp l hx hbad
    obtain ⟨ν,hν,a,j,hMarker,hCount⟩ := fixedBorderBadPants_pos_count (AC) (J₀) o hn (RG₀)
      p l hg S R hS hR hx hbad
    rw [(hM' ν a (Finset.mem_Icc.mp hν).1).2 Y p hp] at hCount
    have hMem : a ∈ badRelativeOrbits (T:=T₀) g (n-k) ν k hr j :=
      Finset.mem_filter.mpr ⟨by simp,hMarker⟩
    exact hCount.trans ((Finset.single_le_sum (f := fun a => M ν a Y)
      (fun _ _ => zero_le) hMem).trans
      ((Finset.single_le_sum (f := fun j => Z ν j Y) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun ν => V ν Y) (fun _ _ => zero_le) hν)))
  refine (meas_le_lintegral₀ hW.aemeasurable (fun _ h => h)).trans_eq ?_
  change (∫⁻ Y, W Y ∂markedComplementWP hn s) = _
  unfold W
  rw [lintegral_finsetSum _ (fun ν _ => hV ν)]
  apply Finset.sum_congr rfl
  intro ν hν
  unfold V
  rw [lintegral_finsetSum _ (fun j _ => hZ ν j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold Z
  rw [lintegral_finsetSum _ (fun a _ => hm ν a)]
  exact Finset.sum_congr rfl (fun a _ => (hM' ν a (Finset.mem_Icc.mp hν).1).1)

end WP.V5.Stage1.LiteralCutTransplant
