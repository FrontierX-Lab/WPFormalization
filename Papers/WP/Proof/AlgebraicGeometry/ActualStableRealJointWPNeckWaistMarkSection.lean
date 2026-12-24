import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistLocalized
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleRecover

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

theorem marks_near (hK : ActualReflection h₁ K.J) (i : J₀) {x : E}
    (hx : x ∈ interior hr i) (m : X₁) (hm : K.projection i x = π₁ m)
    {U : Set E} (hU : U ∈ 𝓝 x) :
    ∀ᶠ z in 𝓝 m, ∃ y ∈ U, y ∈ interior hr i ∧ K.projection i y = π₁ z := by
  obtain ⟨s, T, hT, ht, he, τ, hτ, h⟩ := reflected_projection hr K.J hK
  obtain ⟨k, hk⟩ := reflected_orbit hr s he τ hτ T ht hT
  obtain ⟨W, hW, ho, hx'⟩ := _root_.mem_nhds_iff.mp hU
  have hpre : k m ∈ orbitPatch hr i ((c₂) ⁻¹' W) := by
    refine ⟨c₁ x, ?_, (read_reflected K τ k hk h i _ _).mp
      ((read_real K i x m).mpr ⟨hx, hm⟩)⟩
    simpa using hx'
  have hw := orbitPatch_open hr i (ho.preimage (c₂).continuous)
  filter_upwards [hk.1.continuousAt.eventually (hw.eventually_mem hpre)] with z hz
  obtain ⟨y, hy, hy'⟩ := hz
  refine ⟨c₂ y, hW hy, (read_real K i _ _).mp ?_⟩
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (read_reflected K τ k hk h i _ _).mpr hy'

theorem mark_section (hK : ActualReflection h₁ K.J) (i : J₀) {x : E} {m : E → X₁}
    (hx : x ∈ interior hr i) (hf : Subsingleton (Y i x ⟶ Y i x))
    (hm : Represented m x) (he : ∀ᶠ y in 𝓝 x, K.projection i y = π₁ (m y))
    (ha : PM(m x) < turnRadius ^ 2 / 2) :
    ∃ r : X₁ → E, r (m x) = x ∧ (∀ᶠ y in 𝓝 x, r (m y) = y) ∧
      ∀ᶠ z in 𝓝 (m x), ContinuousAt r z ∧ m (r z) = z := by
  classical
  obtain ⟨u, hu, hπ⟩ := (marked_cover hr t).isLocalHomeomorphOn (m x) ha
  obtain ⟨W, hW, hi⟩ := stack_germ K i hx hf
  obtain ⟨U, hU, ho, hx'⟩ := _root_.mem_nhds_iff.mp
    ((show ∀ᶠ y in 𝓝 x, y ∈ W from hW).and
      (he.and (hm.continuous.eventually (u.open_source.eventually_mem hu))))
  let r := invFunOn m U
  have hr' (y) (hy : y ∈ U) : r (m y) = y := by
    apply Set.InjOn.leftInvOn_invFunOn _ hy
    intro a ha' b hb e
    exact hi (hU ha').1 (hU hb).1 (by rw [(hU ha').2.1, (hU hb).2.1, e])
  have ht := marks_near K hK i hx _ he.self_of_nhds (ho.mem_nhds hx')
  have h : ∀ᶠ z in 𝓝 (m x), r z ∈ U ∧ r z ∈ interior hr i ∧ m (r z) = z := by
    filter_upwards [ht, u.open_source.eventually_mem hu] with z hz hz'
    obtain ⟨y, hy, hy', he'⟩ := hz
    have hm' : m y = z := by
      apply u.injOn (hU hy).2.2 hz'
      rw [← hπ]
      exact (hU hy).2.1.symm.trans he'
    rw [← hm', hr' y hy]
    exact ⟨hy, hy', rfl⟩
  refine ⟨r, hr' x hx', (ho.eventually_mem hx').mono hr', ?_⟩
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  obtain ⟨hz₀, hz₁, hz₂⟩ := hz.self_of_nhds
  refine ⟨?_, hz₂⟩
  rw [ContinuousAt, tendsto_def]
  intro B hB
  have hB' := marks_near K hK i hz₁ z ((hU hz₀).2.1.trans (by rw [hz₂]))
    (inter_mem hB (ho.mem_nhds hz₀))
  filter_upwards [hz, hB'] with v hv hv'
  obtain ⟨y, ⟨hy, hy'⟩, _, he'⟩ := hv'
  have hy₀ : r v = y := hi (hU hv.1).1 (hU hy').1 (by rw [(hU hv.1).2.1, hv.2.2, he'])
  change r v ∈ B
  rwa [hy₀]

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
