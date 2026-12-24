import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowDeveloped

/-! The marked field is unchanged by holomorphic changes of fibre coordinates. -/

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
namespace Drop.Genus
open Drop.Several
open scoped ComplexConjugate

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
variable {m : ℕ}
local notation "B" => Model m × ℂ
local notation "J₄" => Hermitian.J m
local notation "K" => prodJ (Hermitian.J m)
local notation "A₄" => ver (Model m) 1
local notation "B₄" => ver (Model m) Complex.I
local notation "Z₄" => (A₄, B₄)
open Relative
variable {x : Model m} {z : ℂ} {a : Model m × ℂ → ℂ} {f g : Model m × ℂ → ℝ}
local notation "F" => Many.leafMove a
local notation "D" => fderiv ℝ (Many.leafMove a) (x, z)
local notation "l" => fibreMap a (x, z)

local notation "Ch" => Physical.Liouville.Charts
variable {b : Model m × ℂ → ℂ}



variable (v : Model m)
local notation "Λ" f:max => Liouville.lift Z₄ (basePair J₄ v) (asComplex f)

open Physical.Holonomy Physical.Holonomy.Goldman
open scoped Matrix.Norms.Elementwise

open Physical.Holonomy.Goldman.Periods.Reflection

theorem velocity_identity (hf : ContDiff ℝ ∞ f) (hb : ∀ᶠ q in 𝓝 (x, z), RegularMap b q)
    (h₁ : Ch f b (x, z)) :
    markedCurrent J₄ b x v z =
      Reflection.mirror (frameVelocity (b (x, z)) (horizontalVelocity v b f (x, z))
        ((dz Z₄ (horizontalVelocity v b f) (x, z) / dz Z₄ b (x, z)).im / 2)) := by
  obtain ⟨_, hh⟩ := developed_derivative (q := id) (p := z) J₄ hf
    (Eventually.of_forall (fun _ => contDiffAt_id)) h₁
  have he := velocity_germ (q := id) (p := z) J₄ b v (log_recovered h₁) continuousAt_id
  unfold markedCurrent intrinsicPath
  apply congrArg Reflection.mirror
  rw [← he.self_of_nhds]
  exact (hh v).1.unique (developed_velocity v hf hb)

theorem marked_transfer (ha : AnalyticAt ℂ a (x, z)) (hn : deriv (l) z ≠ 0)
    (hb : ∀ᶠ p in 𝓝 ((F) (x, z)), RegularMap b p) :
    markedCurrent J₄ (b ∘ (F)) x v z = markedCurrent J₄ b x v (a (x, z)) := by
  have hh : AnalyticAt ℂ (F) (x, z) := analyticAt_fst.prod ha
  have hd : ∀ᶠ p in 𝓝 (x, z), RegularMap (b ∘ (F)) p := by
    filter_upwards [Many.leafMove_near ha hn, hh.continuousAt.eventually hb] with p hp hp'
    exact (Many.leafMove_regular hp.1 hp.2 hp').1
  obtain ⟨f₀, hf, h₁, _⟩ := map_extension hd
  obtain ⟨g₀, hg, h₂, _⟩ := map_extension hb
  rw [velocity_identity v hf hd h₁, velocity_identity v hg hb h₂,
    velocity_transfer v ha hn hb hf hg h₁ h₂, rate_transfer v ha hn hb hf hg h₁ h₂]
  rfl

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
