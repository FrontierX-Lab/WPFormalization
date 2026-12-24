import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackPatch
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistStackSpeed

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

open Physical.Holonomy


set_option maxHeartbeats 800000 in
-- The common pants decomposition simultaneously indexes all sufficiently short outside curves.
theorem outside_normal (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) →
      c₁ x ∈ ((H₀).piece l).support → K.moment (J l) x < turnRadius ^ 2 / 2 →
      liouville (K.N.metrics.curvature 0 (J l) x) ≠ 0 →
      ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y)) →
      ∃ C V' : E → ℝ, ContDiffAt ℝ 1 C x ∧ ContDiffAt ℝ 1 V' x ∧ V' x ∈ Icc (0 : ℝ) 1 ∧
      (∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val < δ → ∀ τ,
        (∀ v, K.N.metrics.curvature 0 (J l) x ![τ, v] = -(Outside.distance (m x) w.val *
          fderiv ℝ (fun z => Outside.distance (m z) w.val) x v)) →
        liftedAngle hr t (J l) C x ![τ] = 0 ∧ fderiv ℝ V' x τ = 0) ∧
      ∀ τ, (∀ v, K.N.metrics.curvature 0 (J l) x ![τ, v] = -fderiv ℝ (K.moment (J l)) x v) →
        liftedAngle hr t (J l) C x ![τ] = 1 ∧ fderiv ℝ V' x τ = 0 := by
  classical
  obtain ⟨δ, hδ, hd⟩ := stack_normal_patch K hK l x₀ hx₀ hz
  refine ⟨min δ (1 / 2), lt_min hδ (by norm_num), ?_⟩
  filter_upwards [hd] with x h hx hx' ha hn m hm he
  have hq : PM(m x) < turnRadius ^ 2 / 2 := by
    unfold MeasuredCut.moment at ha
    rw [Function.comp_apply, he.self_of_nhds] at ha
    exact ha
  obtain ⟨D₁, i, _, hi, h₁'⟩ := active_frame h₁ K.stable (Fin.succ_ne_zero t).symm (m x) hq
  obtain ⟨D, j, hj, hj', hL⟩ := Outside.full_pants D₁ i hi (m x) (h₁'.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := Leading.Fixed.exists_chart
    (S := Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)) D
  obtain ⟨B, hc, hb⟩ := K.marked_plots (J l) hx.2 hm he 1 D F
  let M := actualBorderedInversePrecompositionAction (P₁) 0 (actualGeometricMarkingGroup (P₁))
  have hv : (BorderedWP.move (P₁) 0 M 1) ∘ m = m := funext fun _ => M.action.one_smul _
  rw [hv] at hc hb
  have hl : cuff D j (m x) < turnRadius := by
    rw [← Outside.distance_cuff, hj', Outside.distance_cuff]
    exact h₁'
  let T := Finset.univ.filter fun q => q ≠ j ∧ cuff D q (m x) < δ
  have ht (q) : q ∈ T.toList ↔ q ≠ j ∧ cuff D q (m x) < δ := by simp [T]
  obtain ⟨C, V', hC, hV, hV', hzero, hunit⟩ := h hx hx' m hm he D B j hj hl T.toList
    T.nodup_toList (fun hj₀ => ((ht j).mp hj₀).1 rfl) (fun q hq => ((ht q).mp hq).2)
    hc _ hb hn
  refine ⟨C, V', hC, hV, hV', ?_, fun τ hτ =>
    hunit τ (primary_speed K (J l) hm he B hj hl hτ)⟩
  intro w hw τ hτ
  obtain ⟨q, hqw⟩ := hL w (hw.trans_le (min_le_right _ _))
  have hq₀ : q ≠ j := by
    rintro rfl
    exact Outside.different hj w hqw
  have he' (y : E) : Outside.distance (m y) w.val = cuff D q (m y) :=
    hqw ▸ (Outside.distance_cuff D q (m y))
  have hd' : cuff D q (m x) < δ := (he' x).symm.trans_lt (hw.trans_le (min_le_left _ _))
  apply hzero q ((ht q).mpr ⟨hq₀, hd'⟩) τ
  intro v
  rw [hτ, he' x, show (fun z => Outside.distance (m z) w.val) = cuff D q ∘ m from funext he']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
