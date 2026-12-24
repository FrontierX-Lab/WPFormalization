import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistOutside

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
local notation "F₁" => actualWPStableFN g (n + 1) h₁ 0 (fun _ => le_rfl)

def OutsideNormal (l : N) (δ : ℝ) (x : E) : Prop :=
  x ∈ interior hr (J l) → K.moment (J l) x < δ →
  liouville (K.N.metrics.curvature 0 (J l) x) ≠ 0 →
      ∀ m : E → X₁, Represented m x → (∀ᶠ y in 𝓝 x, K.projection (J l) y = π₁ (m y)) →
      ∃ C V' : E → ℝ, ContDiffAt ℝ 1 C x ∧ ContDiffAt ℝ 1 V' x ∧ V' x ∈ Icc (0 : ℝ) 1 ∧
      (∀ w : Outside.curves (P₁) 0 t.succ, Outside.distance (m x) w.val < δ → ∀ τ,
        (∀ v, K.N.metrics.curvature 0 (J l) x ![τ, v] = -(Outside.distance (m x) w.val *
          fderiv ℝ (fun z => Outside.distance (m z) w.val) x v)) →
        liftedAngle hr t (J l) C x ![τ] = 0 ∧ fderiv ℝ V' x τ = 0) ∧
      ∀ τ, (∀ v, K.N.metrics.curvature 0 (J l) x ![τ, v] = -fderiv ℝ (K.moment (J l)) x v) →
        liftedAngle hr t (J l) C x ![τ] = 1 ∧ fderiv ℝ V' x τ = 0

theorem outside_uniform (hK : ActualReflection h₁ K.J) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ l : N, ∀ x ∈ ((H₀).piece l).realSupport, OutsideNormal K l δ x := by
  apply eventually_all.mpr
  intro l
  let P := fun L : Set E => ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ L, x ∈ ((H₀).piece l).realSupport →
    OutsideNormal K l δ x
  suffices h : P ((H₀).piece l).realSupport by
    exact h.mono fun _ hδ x hx => hδ x hx hx
  apply ((H₀).piece l).compactReal.induction_on (p := P)
  · exact Eventually.of_forall fun _ _ h => (notMem_empty _ h).elim
  · exact fun _ _ hst ht => ht.mono fun _ h x hx => h x (hst hx)
  · intro L T hL hT
    filter_upwards [hL, hT] with ε hl ht x hx
    exact hx.elim (hl x) (ht x)
  intro y hy
  have hy' : y ∈ (Y₀).chart (J l) := ((H₀).piece l).inside hy
  by_cases hz : (sectionAt hr t).coord (J l) y = 0
  · obtain ⟨r, hr', hh⟩ := outside_normal K hK l y hy' hz
    refine ⟨_, mem_nhdsWithin_of_mem_nhds hh, ?_⟩
    have h₀ : 0 < turnRadius ^ 2 / 2 := half_pos (pow_pos turnRadius_pos 2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr'),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₀)] with δ hδ hδ' x hx hs hi hm hn m hM he
    obtain ⟨C, V', hC, hV, hv, hz', hu⟩ := hx hi hs (hm.trans hδ') hn m hM he
    exact ⟨C, V', hC, hV, hv, fun w hw => hz' w (hw.trans hδ), hu⟩
  obtain ⟨r, hr', hh⟩ := away_pair hr (sectionFN (F₁) K.waist) K.O K.J K.reads
    (J l) hy' t hz
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp hh), ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr')] with δ hδ x hx _ hi hm
  exact ((hm.trans hδ).not_ge (hx hi.2)).elim

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
