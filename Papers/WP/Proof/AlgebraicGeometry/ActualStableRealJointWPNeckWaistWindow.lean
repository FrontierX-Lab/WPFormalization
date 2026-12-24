import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistAway
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistCollision
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckReflectedOrbit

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

variable (s : MulAut (Deck (actualWPReference g (n + 1) (stable_succ hr)).val))
    (he : ∀ i, IsConj ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)⁻¹
      (s ((actualWPPeripheral g (n + 1) (stable_succ hr)).generator i)))
    (τ : BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0 →
      BorderedWP.MarkedRepresentation (actualWPPeripheral g (n + 1) (stable_succ hr)) 0)
    (hτ : ∀ w b, (τ w).val.hom b = reflectingPSL (w.val.hom (s b)))

theorem atlas_away {i : J₀} {x : V} (hx : x ∈ D₀ i)
    (hz : transverseCoord hr t i x ≠ 0) :
    ∃ W ∈ 𝓝 ((Q).orbit ⟨i, x, hx⟩), ∀ γ : ℝ → (Q).Orbits,
      (∀ a, γ a ∈ W) → AtlasZero hr t γ := by
  choose U hU h using fun l => atlas_away_piece hr t ((Q).orbit ⟨i, x, hx⟩)
    ((H₀).piece l) (fun _ hy he' hz' => hz (transverse_equiv hr t hy hx he' hz'))
  refine ⟨_, eventually_all.mpr (show ∀ j, ∀ᶠ w in 𝓝 ((Q).orbit ⟨i, x, hx⟩), w ∈ U j from hU), ?_⟩
  exact fun γ hγ l b => h l γ b fun a => hγ a l

include he hτ in
theorem atlas_window (hs : 2 < 2 * g + (n + 1 - 2)) (ε : ℝ) (hε : 0 < ε)
    (w : (Q).Orbits) :
    ∃ W ∈ 𝓝 w, AtlasLocal hr t W ∧ ∀ r : Raw, rawPoint hr r ∈ W →
      ε ≤ PM(toMarkedClass (τ r)) →
      ∀ γ : ℝ → (Q).Orbits, (∀ a, γ a ∈ W) → AtlasZero hr t γ := by
  obtain ⟨⟨i, x, hx⟩, rfl⟩ := (Q).orbit_surjective w
  obtain ⟨l, ⟨⟨y, hy⟩, u⟩, hu⟩ := (H₀).covers i x hx
  let v := (H₀).piece l
  have h : (Q).orbit ⟨i, x, hx⟩ = (Q).orbit ⟨v.target, y, v.inside hy⟩ :=
    ((Q).orbit_eq _ _).mpr ⟨u⟩
  rw [h]
  by_cases hz : transverseCoord hr t v.target y = 0
  · have hv : v.support ∈ 𝓝 y := by
      have hp : 0 < v.weight y := hu
      filter_upwards [v.smooth.continuous.continuousAt.eventually (lt_mem_nhds hp)] with z hz'
      exact v.supported z (ne_of_gt hz')
    obtain ⟨W, hW, hL⟩ := atlas_collision hr t l (v.inside hy) hv hz
    have hm := small_moment hr v.target s he τ hτ hs (v.inside hy) t hz ε hε
    obtain ⟨A, hA, ho, ha⟩ := _root_.mem_nhds_iff.mp hm
    have hb := (orbitPatch_open hr v.target ho).mem_nhds
      (show (Q).orbit ⟨v.target, y, v.inside hy⟩ ∈ orbitPatch hr v.target A from
        ⟨y, ha, v.inside hy, rfl⟩)
    refine ⟨_, inter_mem hW hb, fun α hc hp hα => hL α hc hp
      (fun z a => ⟨(hα z a).1.1, (hα z a).2⟩), ?_⟩
    rintro r ⟨_, b, hm', hd, he'⟩ hr'
    obtain ⟨ht, hv'⟩ := rawPoint_lift hr v.target hd he'.symm
    exact (not_lt_of_ge hr' (hA hm' ht r hv')).elim
  obtain ⟨W, hW, hL⟩ := atlas_away hr t (v.inside hy) hz
  refine ⟨W, hW, ?_, fun _ _ _ => hL⟩
  intro Z _ α _ _ hα z
  exact Eventually.of_forall fun y => iff_of_true
    (hL (α y) fun a => (hα y a).1) (hL (α z) fun a => (hα z a).1)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
