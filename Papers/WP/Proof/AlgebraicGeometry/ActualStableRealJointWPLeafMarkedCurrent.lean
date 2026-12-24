import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedWord


/-! The genuine leaf density equals the wedge of derivatives of the marked projective motion. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
open Forget Forget.Descent Pieces Pieces.Moving
open Collision (stable_succ dimension_succ)
open Collision.FibrePatch Forget.Fibre.System
open Physical Physical.SmoothCurves Physical.Holonomy.Goldman.Periods
namespace Drop

attribute [local instance] finiteType
local notation "hr₁" => stable_succ hr
local notation "V" => RealModel (WP.dimension g n)
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n
local notation "c₀" => complexify d₀
local notation "R₀" => comparisons hr
local notation "D₀" => dimension_succ hr

open scoped Real

open WP.Geometry.Prestable Physical.Boundary Surface Surface.Sphere Forget.Fibre
open Physical.Liouville Moving.FibreIntegral Metric
local notation "h₄" => (of_decide_eq_true rfl : 2 < 2 * 0 + 4)
local notation "h₅" => (of_decide_eq_true rfl : 2 < 2 * 0 + 5)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 4
local notation "d₅" => WP.dimension 0 5
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension 0 4)
local notation "c₄" => complexify (WP.dimension 0 4)
local notation "J₄" => Hermitian.J (WP.dimension 0 4)
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 4 h₄))
variable {i : Index (families h₄)} {u : RealModel (WP.dimension 0 4)}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains h₄).curve i (complexify (WP.dimension 0 4) u)).prestable.projection]
    (flow : MarkedFlow i u)
    (hx : complexify (WP.dimension 0 4) u ∈ (domains h₄ i).coordinates.domain)
    (S : Forget.Fibre.System (forget h₄)
      ((domains h₄).curve i (complexify (WP.dimension 0 4) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog fourMetric hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise

theorem calibrated_current (hz : z ∈ ball (0 : ℂ) (S.disk k).small.r)
    (he : parametrization h₄ (S.disk k) z = loc h₄ (Y) false (flow.affineDisk 0)) :
    ∃ b : B → ℂ, AnalyticAt ℂ b (c₄ u, z) ∧ b (c₄ u, z) = 0 ∧
      ∀ᶠ w in 𝓝 z,
        let g := flow.plane ∘ leafMove b
        let Z := fun v => markedCurrent J₄ g (c₄ u) (c₄ v)
        (∀ v, ContDiffAt ℝ ∞ (Z v) w) ∧
        (∀ (a : W₄) (v : V₄),
          Jet (markedPath J₄ (flow.wordPlane a ∘ leafMove b) (c₄ u) (c₄ v) w)
            (velocity flow.regular v a + act ((flow.f u).val.hom a) (Z v w))) ∧
        ∀ s t, traceWedge (fderiv ℝ (Z s) w) (fderiv ℝ (Z t) w) =
          traceWedge (deformation J₄ φ₄ (c₄ s) (c₄ u, w))
            (deformation J₄ φ₄ (c₄ t) (c₄ u, w)) := by
  obtain ⟨b, hb, h₀, hg, hp⟩ := calibrated_leaf flow hx S k hz he
  let g := flow.plane ∘ leafMove b
  have ht : Tendsto (fun w => (c₄ u, w)) (𝓝 z) (𝓝 (c₄ u, z)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  refine ⟨b, hb, h₀, ?_⟩
  filter_upwards [ht.eventually hb.eventually_analyticAt, ht.eventually hg.eventually_nhds,
    ht.eventually hp.eventuallyEq_nhds] with w hw hr hv
  obtain ⟨_, hm⟩ := marked_current J₄ hr
  refine ⟨fun v => (hm (c₄ v)).2.1, fun a v => calibrated_word flow a hw hr v, ?_⟩
  have he' (v) : deformation J₄ φ₄ (c₄ v) (c₄ u, w) =
      deformation J₄ (poincareLog g) (c₄ v) (c₄ u, w) :=
    (beltrami_germ hv (ver (Model d₄) 1, ver (Model d₄) Complex.I)
      (basePair J₄ (c₄ v))).self_of_nhds
  intro s t
  rw [he', he']
  exact marked_wedge J₄ hr (c₄ s) (c₄ t)


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
