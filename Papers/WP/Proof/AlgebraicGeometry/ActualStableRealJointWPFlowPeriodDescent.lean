import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPeriodJump
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowTrace

/-! The actual marked fields induce the full fibre trace in local charts. -/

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
variable {hr}
local notation "h₄" => hr
local notation "h₅" => stable_succ hr
local notation "U₄" => uniformizes h₄
local notation "d₄" => WP.dimension g n
local notation "d₅" => WP.dimension g (n + 1)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension g n)
local notation "c₄" => complexify (WP.dimension g n)
local notation "J₄" => Hermitian.J (WP.dimension g n)
local notation "W₄" => Deck (Subtype.val (actualWPReference g n h₄))
variable {i : Index (families hr)} {u : RealModel (WP.dimension g n)}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains hr).curve i
    (complexify (WP.dimension g n) u)).prestable.projection]
    (flow : Surface.Path.MarkedFlow hr i u)
    (hx : complexify (WP.dimension g n) u ∈
      (domains hr i).coordinates.domain)
    (S : Forget.Fibre.System (forget hr)
      ((domains hr).curve i (complexify (WP.dimension g n) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog (markedMetric h₄) hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise


open Physical.Liouville.Puncture
local notation "𝔻" => ball (0 : ℂ) 1
variable (v₁ v₂ : RealModel (WP.dimension g n))
local notation "e₀" => c₄ v₁
local notation "r₀" => c₄ v₂
local notation "pm" a:max => parametrization h₄ (System.disk S a)
local notation "pr₀" => Surface.Path.MarkedFlow.projection flow
local notation "Λ" a:max => leafLog (markedMetric h₄) hx S a
variable (F H : ℂ → Mat) (f : ℂ → ℝ)
local notation "β" a:max => traceOn 𝔻 pr₀ (pm a) F H f
local notation "τ" a:max b:max =>
  Forget.Fibre.Disk.change (Forget.Fibre.Disk.small (System.disk S a))
  (Forget.Fibre.Disk.small (System.disk S b))
variable (h : Surface.Path.MarkedFlow.Control hr i flow)
local notation "U₀" => velocity (Surface.Path.MarkedFlow.regular flow) v₁
local notation "V₀" => velocity (Surface.Path.MarkedFlow.regular flow) v₂
local notation "ρ₀" => Surface.Path.MarkedFlow.f flow u
local notation "P₄" => actualWPPeripheral g n h₄
local notation "Z₁" => Surface.Path.MarkedFlow.Z flow h v₁
local notation "Z₂" => Surface.Path.MarkedFlow.Z flow h v₂
local notation "Gₜ" t:max => PeripheralSystem.generator (P₄) t

theorem actual_charts : TraceCharts flow hx S v₁ v₂ Z₁ Z₂ := by
  intro a w hw ho
  obtain ⟨b,hb,hd,hp,he⟩ := flow.lift_trace S a h hw ho
  exact ⟨b, ⟨hb,hd,hp⟩, he v₁ v₂⟩

theorem actual_descent {q : W₄ → ℝ} (hq : cup ρ₀ U₀ V₀ = diff q) :
    ∃ f : ℂ → ℝ, (∀ p ∈ 𝔻, ContDiffAt ℝ ∞ f p) ∧
      (∀ a p, p ∈ 𝔻 → f (flow.deck a p) = traceJump ρ₀ U₀ q a (Z₂ p) + f p) ∧
      liftsForm 𝔻 pr₀ Z₁ Z₂ f := by
  have hH : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ Z₂ p :=
    fun _ hp => (flow.Z_smooth h v₂).contDiffAt (isOpen_ball.mem_nhds hp)
  have h₂ := fun a p (hp : p ∈ 𝔻) => flow.Z_deck h v₂ a hp
  obtain ⟨f,hf,hj⟩ := flow.trace_scalar hq hH h₂
  refine ⟨f,hf,hj,?_⟩
  intro v b c p hb hc
  have he := hc.2.2.trans hb.2.2.symm
  obtain ⟨a,ha⟩ := (flow.projection_eq _ hb.2.1).mp he.self_of_nhds
  have ht : Tendsto (flow.deck a ∘ c) (𝓝 p) (𝓝 (b p)) := by
    rw [← ha]
    exact ((flow.deck_smooth a hc.2.1).continuousAt.comp hc.1.continuousAt).tendsto
  obtain ⟨r,hr',hi⟩ := flow.projection_inj hb.2.1
  have ha' : b =ᶠ[𝓝 p] flow.deck a ∘ c := by
    filter_upwards [he, hb.1.continuousAt.eventually (ball_mem_nhds _ hr'),
      ht.eventually (ball_mem_nhds _ hr')] with y hy hv hv'
    exact hi hv hv' (hy.symm.trans (flow.deck_proj _ _).symm)
  have hd : ContDiffAt ℝ ∞ c p := hc.1.contDiffAt.restrict_scalars ℝ
  apply form_change (a := a) (U := U₀) (W := V₀) (ρ := ρ₀) (z := q)
  · exact ((hH _ hc.2.1).comp p hd).differentiableAt (by simp)
  · exact ((hf _ hc.2.1).comp p hd).differentiableAt (by simp)
  · exact (congrArg Z₁ ha.symm).trans (flow.Z_deck h v₁ a hc.2.1)
  · filter_upwards [ha', hc.near isOpen_ball] with w hw hw'
    exact (congrArg Z₂ hw).trans (h₂ a _ hw'.2.1)
  filter_upwards [ha', hc.near isOpen_ball] with w hw hw'
  exact (congrArg f hw).trans (hj a _ hw'.2.1)

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
