import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubePrepared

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
theorem prepared_tube (hK : ActualReflection h₁ K.J) (l : N) (x₀ : E)
    (hx₀ : x₀ ∈ (Y₀).chart (J l)) (hz : (sectionAt hr t).coord (J l) x₀ = 0) :
    ∃ (p : K.PhasePatch (J l)) (d : ℝ), p.CenteredPatch ∧ 0 < d ∧ d ≤ 1 / 2 ∧
      ∀ᶠ x in 𝓝 x₀, x ∈ interior hr (J l) → c₁ x ∈ ((H₀).piece l).support →
      K.moment (J l) x < d ^ 2 / 2 →
      ∃ T : WaistTube K (J l), T.display T.marked = x ∧ Nonempty (T.PhaseData p (d / 2)) := by
  obtain ⟨p, hpc, hp⟩ := K.centered_patch_nodes hK (J l) x₀ hx₀ hz K.turns_all
  have hu : p.domain ∈ 𝓝 x₀ := by
    filter_upwards [hp] with y hy
    exact p.covered (subset_tsupport p.weight (show p.weight y ≠ 0 by rw [hy]; exact one_ne_zero))
  obtain ⟨ε, hε, h⟩ := WaistTube.residual_winding hK
  obtain ⟨d, hd, hd', hd₀, hs⟩ := local_tube K hK l x₀ hx₀ hz _ hu ε hε
  refine ⟨p, d, hpc, hd, hd₀, ?_⟩
  filter_upwards [hs] with x hx hi h₀ ha
  obtain ⟨T, ⟨j, hj, hb, hl, hL⟩, he, hp', hc⟩ := hx hi ha
  have hm := ((T.chart.mem_indices _ _).mp T.marked_index).1
  have hw := h l T p j hb hj (hl _ hm) (fun q hq => (hc q hq).trans_le hd')
    (by rw [he]; exact h₀) (hp' _ T.marked_mem)
  obtain ⟨T', he', hh⟩ := T.prepare_phase hK p j hj hb hl hL hp' hw
  exact ⟨T', he'.trans he, hh⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
