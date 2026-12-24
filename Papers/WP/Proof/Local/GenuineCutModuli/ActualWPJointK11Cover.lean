import Papers.WP.Proof.Local.GenuineCutModuli.ActualWPUniformK11Cover

/-! The K.11 bound on the actual joint family with the original projected good-pants test. -/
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

open Filter
open scoped _root_.Topology
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers

local notation "JO" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => WeilPeterssonGeometry.toIntersectionRealization (JO)
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "AC" => actual_canonical_WP_ambient_curve_compatibility I₀ h₀
local notation "A" => actualWPAmbientRealizationOfCohomologicalComparison I₀ h₀
local notation "H" => actualHyperbolicCurveGeometryOfCohomologicalComparison I₀ h₀

local notation "G₀" => actualWeilPeterssonGeometryOfCohomologicalComparison I₀ h₀
local notation "J₀" => actualCanonicalWPCuts I₀ h₀

/-- Any compatible glued sample, over all choices of the physical twists and lifts. -/
def actualRejectedComplement {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (s : PositiveOldLengths k) (S R : ℝ) :
    Set ((G₀).Moduli g (n - k) (markedComplementLengths hn s)) :=
  {Y | ∃ p, ReadsFixedWPComplement (AC) (J₀) (W₀) D o hg hn s Y p ∧
    ∃ l hx, physicalRejection I₀ h₀ o hg p S R l hx}

/-- The previous exact event is included in this set, with the same original test. -/
theorem original_K11_rejection_subset {g n k : ℕ} (D : ClassicalBorderedSlices (W₀))
    (o : PantsStarOrbit (T₀) g n k) (hg : 2 ≤ g) (hn : 2 * k ≤ n)
    (F : ClassicalFixedBorderPantsSource (AC) (J₀) (W₀) D o hg hn)
    (s : PositiveOldLengths k) (τ : MarkedTwists s) (S R : ℝ) (hs : ∀ i, s.val i ≤ S)
    (l : ∀ X : (G₀).Moduli g n (fun _ => 0), SL2Lift (sourceDeck ((A).model g n X).surface)) :
    fixedBorderBadPantsEvent (AC) (J₀) (W₀) D o hg hn F s τ S R hs l ⊆
      actualRejectedComplement D o hg hn s S R := by
  intro Y hbad
  exact ⟨F.glue s τ Y,F.same_complement s τ Y,l _,
    fun i => ((F.physical s τ Y).1 i).trans_le (hs i),hbad⟩

set_option maxHeartbeats 2200000 in
-- The actual normalized WP slice and an upper cover are both provided here.
theorem actual_joint_K11_cover (k : ℕ) (hk : 1 ≤ k) :
    ∃ (C : ℝ) (D : ClassicalBorderedSlices (W₀)), 0 < C ∧
      (∀ g n (st : Stable g n) L hL,
        (D.typeSource g n st).family.measure L hL = actualWPStableMeasure g n st L hL ∧
        (D.typeSource g n st).toOriginal L hL = (actualWPStableModuliEquiv g n L st hL).symm) ∧
      ∀ n : ℕ → ℕ,
      (∀ᶠ g in atTop, 2*k ≤ n g ∧ ((n g-k:ℕ):ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2*k ≤ n g)
        (o : PantsStarOrbit (T₀) g (n g) k) (s : PositiveOldLengths k) (S R : ℝ),
        0 ≤ S → 0 ≤ R → (∀ i, s.val i ≤ S) →
        ∃ U, MeasurableSet U ∧ actualRejectedComplement D o hg hn s S R ⊆ U ∧
          markedComplementWP hn s U ≤
            ENNReal.ofReal (C*Real.exp (C*(S+R+1))*(1+S+R)^C*(g:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨D,hD⟩ := exists_actual_canonical_positive_WP_bordered_slices I₀ h₀
  obtain ⟨C,hC,H₁⟩ := canonical_wp_K11_uniform_cover I₀ h₀ k hk
  refine ⟨C,D,hC,hD,fun n hn => ?_⟩
  filter_upwards [H₁ n hn] with g h
  intro hg hkg o s S R hS hR hs
  obtain ⟨U,hU,he,hμ⟩ := h hg hkg o D s S R hS hR hs
  refine ⟨U,hU,?_,hμ⟩
  rintro Y ⟨p,hp,l,hx,hbad⟩
  exact he Y p hp l hx hbad

end WP.V5.Stage1.LiteralCutTransplant
