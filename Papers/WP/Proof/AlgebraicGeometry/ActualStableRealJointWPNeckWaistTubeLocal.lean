import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeAssemble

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

theorem WaistTube.center_display {K : MeasuredCut hr t a} {i : J₀} (T : WaistTube K i) :
    T.maps T.marked 0 = T.display T.marked := by
  have he : motion hr T.frame T.slots T.marked T.marked = 0 := by
    funext j; simp [motion]
  rw [display, slice_fixed, he]

set_option maxHeartbeats 1100000 in
-- Uniform collars supply the primary direction and all short transverse directions.
theorem local_tube (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0)
    (U : Set E) (hU : U ∈ 𝓝 x₀) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ ε ∧ d ≤ 1 / 2 ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) → K.moment (J l) x < d ^ 2 / 2 →
      ∃ T : WaistTube K (J l), T.Aligned (d / 2) ∧ T.display T.marked = x ∧
        (∀ n ∈ T.window, ∀ u, T.maps n u ∈ U) ∧
        ∀ q ∈ T.slots, cuff T.pants q T.marked < d := by
  classical
  obtain ⟨δ, hδ, hs⟩ := actual_stack K hK (J l) x₀ hx₀ hz U hU
  let d := min (min δ ε) turnRadius
  have hd : 0 < d := lt_min (lt_min hδ hε) turnRadius_pos
  have hd' : d ≤ turnRadius := min_le_right _ _
  have hd₀ : d ≤ 1 / 2 := hd'.trans (min_le_left _ _)
  refine ⟨d, hd, (min_le_left _ _).trans (min_le_right _ _), hd₀, ?_⟩
  filter_upwards [hs] with x h hx ha
  obtain ⟨m, hm, he⟩ := chart_lift hr K.waist K.J K.O K.plots (J l) x hx.2
  change ∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y) at he
  have hq : PM(m x) < d ^ 2 / 2 := by
    unfold MeasuredCut.moment at ha
    rw [Function.comp_apply, he.self_of_nhds] at ha
    exact ha
  have hq' : PM(m x) < turnRadius ^ 2 / 2 :=
    hq.trans_le (div_le_div_of_nonneg_right (pow_le_pow_left₀ hd.le hd' 2) (by norm_num))
  obtain ⟨D₁, i, _, hi, h₁'⟩ := active_frame h₁ K.stable (Fin.succ_ne_zero t).symm (m x) hq'
  obtain ⟨D, j, hj, hj', hL⟩ := Outside.full_pants D₁ i hi (m x) (h₁'.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := every_chart h₁ D
  have hl : cuff D j (m x) < turnRadius := by
    rw [← Outside.distance_cuff, hj', Outside.distance_cuff]
    exact h₁'
  have hlj : cuff D j (m x) < d := by
    rw [(active_read h₁ K.stable F hj _ hl).1] at hq
    nlinarith
  let S := Finset.univ.filter fun q => cuff D q (m x) < d
  have ht (q) : q ∈ S.toList ↔ cuff D q (m x) < d := by simp [S]
  obtain ⟨b, hb, hb', k, hk, hk'⟩ := h hx m hm he D F S.toList S.nodup_toList
    (fun q hq => ((ht q).mp hq).trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  refine assemble_tube K hK _ hx hm he F j hj hl S.toList S.nodup_toList ((ht j).mpr hlj)
    hd hd₀ (fun q => (ht q).mp) ?_ hb U hb' hk hk'
  intro w hw
  obtain ⟨q, hq⟩ := hL w (hw.trans_le hd₀)
  refine ⟨q, (ht q).mpr ?_, ?_, hq⟩
  · rwa [← Outside.distance_cuff, hq]
  rintro rfl
  exact Outside.different hj w hq

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
