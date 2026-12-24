import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStack
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugePhaseRank
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCyclePatchUnique

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits WP.Geometry.Cohomology
open WP.Geometry.Prestable ComplexEtale Forget Pieces Forget.Descent
open Collision (stable_succ)
variable {g n : ℕ} (hr : 2 < 2 * g + n)
attribute [local instance] finiteType
local notation "S₀" => arrows hr
local notation "Y₀" => realDiagram S₀
local notation "d₀" => WP.dimension g (n + 1)
local notation "J₀" => Index (families (stable_succ hr))
local notation "V" => Model d₀
local notation "c₁" => complexify d₀
local notation "c₂" => ContinuousLinearEquiv.symm c₁
local notation "Q" => source hr
local notation "D₀" i:max => LocalChart.domain (FramedChart.coordinates (Q i))
local notation "H₀" => cover hr
variable (t : Fin n)

open WP.External.TopPairing WP.External OpenSmoothChartArrows WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Physical.Holonomy.Goldman.Periods Physical.Holonomy.Goldman.Periods.Filling
open Surface Surface.Realizable Physical Physical.Surgery ShortExit
open Reflection Developing.Mirror Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
local notation "h₁" => stable_succ hr
local notation "P₁" => actualWPPeripheral g (n + 1) h₁
local notation "R₁" => actualWPReference g (n + 1) h₁
local notation "Raw" => BorderedWP.MarkedRepresentation P₁ 0
local notation "X₁" => BorderedWP.MarkedClass P₁ 0
local notation "I₁" => Fin d₀
local notation "β" => Deck (Subtype.val (R₁))
local notation "PM" y:max => pairMoment 0 (Fin.succ t) (forgetMarking (P₁) 0 y)

open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.Geometry.HyperbolicModel

open Physical.Boundary Physical.SmoothCurves Physical.Weak
open WP.V5.Local.WeilPetersson
variable {hr} {t} {a : ℝ} (K : MeasuredCut hr t a)
local notation "A" => Fin d₀ → ℝ
local notation "E" => RealModel d₀
local notation "π₁" => forgetMarking (P₁) 0
local notation "J" l:max => Cutoff.target (FiniteCover.piece (H₀) l)
local notation "σ" i:max => OpenLineSection.coord (sectionAt hr t) i
local notation "N" => Fin (Exists.choose (Drop.finite hr))
local notation "Y" i:max x:max => Pieces.curve (Q) i (c₁ x)

theorem secondStack_zero (hK : ActualReflection h₁ K.J) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : N) (D : ReferencePants (R₁) (P₁) g)
      (F : ClassicalFNCoordinates D 0) (i : I₁), BasedWaist D i 0 t.succ →
      ∀ (S : List I₁), S.Nodup → i ∉ S → ∀ m : X₁, (∀ j ∈ S, cuff D j m < δ) →
      ∀ (b : (A) → E) (B : E → ℝ) (w : E → ℂ),
        c₁ (b 0) ∈ ((H₀).piece l).support → Continuous b → Continuous (B ∘ b) →
        (∀ u, b u ∈ interior hr (J l) ∧ K.projection (J l) (b u) = π₁ (waistStack hr F S u m) ∧
          unitPhase ((sectionAt hr t).coord (J l) (b u)) (B (b u)) = w (b u)) →
        ∀ j ∈ S, ∀ k : ℕ, 0 < k → (∀ u, b (waistShift j k u) = b u) →
          ZeroWinding (fun r => w (b (waistShift j r 0))) := by
  obtain ⟨δ, hδ, hd⟩ := second_winding K hK
  refine ⟨δ, hδ, ?_⟩
  intro l D F i hi S hS hi' m hm b B w hb hc hc' he j hj k hk hp
  let d := fun r : ℝ => b (waistShift j r 0)
  have ha : Continuous (fun r : ℝ => waistShift j r (0 : A)) :=
    (waistShift_regular j).continuous.comp (continuous_const.prodMk continuous_id)
  have hper : Periodic d (k : ℝ) := by
    intro r
    unfold d
    rw [add_comm r, ← waistShift_sum, hp]
  have hd' := hd D F i j hi (fun h => hi' (h.symm ▸ hj)) m (hm j hj) l ((c₁) ∘ d)
    (by simpa [d, waistShift] using hb) ((c₁).continuous.comp (hc.comp ha))
    ⟨k, hk, fun r => congrArg (c₁) (hper r)⟩
  have hw : ZeroWinding (fun r => (sectionAt hr t).coord (J l) (d r)) := by
    have hH (r : ℝ) : readsPoint K (J l) (c₁ (d r)) (waistTurn F j r m) := by
      obtain ⟨hy, hy', _⟩ := he (waistShift j r 0)
      rw [waistStack_single hr F S hS m j hj, MeasuredCut.projection,
        K.J.point_eq h₁ _ _ hy.2] at hy'
      exact ⟨hy.1, hy.2.2, hy'⟩
    simpa only [transverseCoord, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
      using hd' hH
  have hq := zeroWinding_phase (B := B ∘ d) hw (hc'.comp ha) hk
    (fun r => congrArg B (hper r))
  have ht : (fun r => unitPhase ((sectionAt hr t).coord (J l) (d r)) ((B ∘ d) r)) =
    (fun r => w (b (waistShift j r 0))) := funext fun r => (he _).2.2
  rwa [← ht]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
