import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistNormalOpen
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistListing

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

def HorizontalAt (i : J₀) (m : E → X₁) (δ : ℝ) (C : E → ℝ) (y : E) : Prop :=
  ContDiffAt ℝ 1 C y ∧ (liouville (K.N.metrics.curvature 0 i y) ≠ 0 →
    (∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m y) w.val < δ → ∀ τ,
      (∀ v, K.N.metrics.curvature 0 i y ![τ, v] = -(Outside.distance (m y) w.val *
        fderiv ℝ (fun z => Outside.distance (m z) w.val) y v)) →
      liftedAngle hr t i C y ![τ] = 0) ∧
    ∀ τ, (∀ v, K.N.metrics.curvature 0 i y ![τ, v] = -fderiv ℝ (K.moment i) y v) →
      liftedAngle hr t i C y ![τ] = 1)

set_option maxHeartbeats 1100000 in
-- Transfer to every nearby short curve using one simultaneous marked decomposition.
theorem horizontal_germ (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ (p : K.PhasePatch (J l)) (δ : ℝ), p.CenteredPatch ∧ 0 < δ ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) → c₁ x ∈ ((H₀).piece l).support →
      K.moment (J l) x < turnRadius ^ 2 / 2 →
      ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y)) →
      ∃ C : E → ℝ, ∀ᶠ y in 𝓝 x, y ∈ interior hr (J l) ∧ y ∈ p.domain ∧ p.weight y = 1 ∧
        HorizontalAt K (J l) m δ C y := by
  classical
  obtain ⟨p, hpc, hp⟩ := K.centered_patch_nodes hK (J l) x₀ hx₀ hz K.turns_all
  have hd : p.domain ∈ 𝓝 x₀ := by
    filter_upwards [hp] with y hy
    exact p.covered (subset_tsupport p.weight (show p.weight y ≠ 0 by rw [hy]; exact one_ne_zero))
  obtain ⟨δ, hδ, hδ'⟩ := actual_stack K hK (J l) x₀ hx₀ hz _ hd
  obtain ⟨ε, hε, hε'⟩ := angle_open K hK
  let d := min (min δ ε) (1 / 2)
  have hd' : 0 < d := lt_min (lt_min hδ hε) (by norm_num)
  refine ⟨p, d / 2, hpc, half_pos hd', ?_⟩
  filter_upwards [hδ', eventually_eventually_nhds.mpr hp] with x h hp' hx hx' ha m hm he
  have hq : PM(m x) < turnRadius ^ 2 / 2 := by
    unfold MeasuredCut.moment at ha
    rw [Function.comp_apply, he.self_of_nhds] at ha
    exact ha
  obtain ⟨D₁, i, _, hi, h₁'⟩ := active_frame h₁ K.stable (Fin.succ_ne_zero t).symm (m x) hq
  obtain ⟨D, j, hj, hj', hL⟩ := Outside.full_pants D₁ i hi (m x) (h₁'.trans_le (min_le_left _ _))
  obtain ⟨F⟩ := Leading.Fixed.exists_chart
    (S := Leading.Fixed.mk g (n + 1) h₁ 0 (fun _ => le_rfl)) D
  have hl : cuff D j (m x) < turnRadius := by
    rw [← Outside.distance_cuff, hj', Outside.distance_cuff]
    exact h₁'
  let T := Finset.univ.filter fun q => q ≠ j ∧ cuff D q (m x) < d
  have ht (q) : q ∈ T.toList ↔ q ≠ j ∧ cuff D q (m x) < d := by simp [T]
  have hj₀ : j ∉ T.toList := fun h' => ((ht j).mp h').1 rfl
  have hx₁ (q) (hq' : q ∈ T.toList) : cuff D q (m x) < min δ ε :=
    ((ht q).mp hq').2.trans_le (min_le_left _ _)
  obtain ⟨b, hb, hb', k, hk, hk'⟩ := h hx m hm he D F T.toList T.nodup_toList
    (fun q hq' => (hx₁ q hq').trans_le (min_le_left _ _))
  obtain ⟨C, hC⟩ := hε' l D F j hj T.toList T.nodup_toList hj₀ m x hx' hl
    (fun q hq' => (hx₁ q hq').trans_le (min_le_right _ _)) hm he b hb
    (hb'.mono fun _ hy => hy.1) k hk hk' p (hb'.mono fun _ hy => hy.2)
  refine ⟨C, ?_⟩
  filter_upwards [hp', hC, hb', nearby_shorts (hr := hr) (t := t) hm D hd' (min_le_right _ _)]
    with y hy hy' hy'' hsmall
  have h₀ := hy''.1.1
  have hs := (hy''.1.2.2 0).1
  have hdom := hy''.2 0
  rw [h₀] at hs hdom
  refine ⟨hs, hdom, hy, hy'.1, ?_⟩
  intro hn
  refine ⟨?_, (hy'.2 hn).2⟩
  intro w hw τ hτ
  have hmain := hsmall w hw
  obtain ⟨q, hqw⟩ := hL w (hmain.trans_le (min_le_right _ _))
  have hq₀ : q ≠ j := by
    rintro rfl
    exact Outside.different hj w hqw
  have he' (z : E) : Outside.distance (m z) w.val = cuff D q (m z) :=
    hqw ▸ (Outside.distance_cuff D q (m z))
  apply (hy'.2 hn).1 q ((ht q).mpr ⟨hq₀, (he' x).symm.trans_lt hmain⟩) τ
  intro v
  rw [hτ, he' y, show (fun z => Outside.distance (m z) w.val) = cuff D q ∘ m from funext he']

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
