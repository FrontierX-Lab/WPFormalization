import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePeriodJump
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyTrace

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
namespace Drop.Several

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
open Physical.Liouville Moving.FibreIntegral Metric Surface.Sphere.Universal
variable {qₙ : ℕ}
local notation "h₄" => stable_count qₙ
local notation "h₅" => stable_count (qₙ + 1)
local notation "U₄" => genusZero_uniformizes h₄
local notation "d₄" => WP.dimension 0 (qₙ + 3)
local notation "d₅" => WP.dimension 0 (qₙ + 4)
local notation "Q₅" => domains h₅
local notation "B" => Model d₄ × ℂ
local notation "R₄" => comparisons h₄
local notation "D₄" => dimension_succ h₄

local notation "V₄" => RealModel (WP.dimension 0 (qₙ + 3))
local notation "c₄" => complexify (WP.dimension 0 (qₙ + 3))
local notation "J₄" => Hermitian.J (WP.dimension 0 (qₙ + 3))
local notation "W₄" => Deck (Subtype.val (actualWPReference 0 (qₙ + 3) h₄))
variable {i : Index (families (stable_count qₙ))} {u : RealModel (WP.dimension 0 (qₙ + 3))}
local notation "Y" => Pieces.curve (domains h₄) i (c₄ u)
variable [Smooth ((domains (stable_count qₙ)).curve i
    (complexify (WP.dimension 0 (qₙ + 3)) u)).prestable.projection]
    (flow : Many.MarkedFlow (stable_count qₙ) i u)
    (hx : complexify (WP.dimension 0 (qₙ + 3)) u ∈
      (domains (stable_count qₙ) i).coordinates.domain)
    (S : Forget.Fibre.System (forget (stable_count qₙ))
      ((domains (stable_count qₙ)).curve i (complexify (WP.dimension 0 (qₙ + 3)) u)))
    (k : Fin S.size) {z : ℂ}

open Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Reflection
local notation "φ₄" => leafLog (markedSphereMetric h₄) hx S k
local notation "G₄" p:max => Pieces.curve (domains h₄) i (Prod.fst p)

open scoped Matrix.Norms.Elementwise


open Physical.Liouville.Puncture
local notation "𝔻" => ball (0 : ℂ) 1
variable (v₁ v₂ : RealModel (WP.dimension 0 (qₙ + 3)))
local notation "e₀" => c₄ v₁
local notation "r₀" => c₄ v₂
local notation "pm" a:max => parametrization h₄ (System.disk S a)
local notation "pr₀" => Many.MarkedFlow.projection flow
local notation "Λ" a:max => leafLog (markedSphereMetric h₄) hx S a
variable (F H : ℂ → Mat) (f : ℂ → ℝ)
local notation "β" a:max => traceOn 𝔻 pr₀ (pm a) F H f
local notation "τ" a:max b:max =>
  Forget.Fibre.Disk.change (Forget.Fibre.Disk.small (System.disk S a))
  (Forget.Fibre.Disk.small (System.disk S b))
variable (h : Many.MarkedFlow.Control (stable_count qₙ) i flow)
local notation "U₀" => velocity (Many.MarkedFlow.regular flow) v₁
local notation "V₀" => velocity (Many.MarkedFlow.regular flow) v₂
local notation "ρ₀" => Many.MarkedFlow.f flow u
local notation "P₄" => actualWPPeripheral 0 (qₙ + 3) h₄
local notation "Z₁" => Many.MarkedFlow.Z flow h v₁
local notation "Z₂" => Many.MarkedFlow.Z flow h v₂
local notation "Gₜ" t:max => PeripheralSystem.generator (P₄) t

theorem actual_charts : TraceCharts flow hx S v₁ v₂ Z₁ Z₂ := by
  intro a w hw ho
  obtain ⟨b,hb,hd,hp,he⟩ := lift_trace flow h hx S a hw ho
  exact ⟨b, ⟨hb,hd,hp⟩, he v₁ v₂⟩

theorem actual_descent {q : W₄ → ℝ} (hq : cup ρ₀ U₀ V₀ = diff q) :
    ∃ f : ℂ → ℝ, (∀ p ∈ 𝔻, ContDiffAt ℝ ∞ f p) ∧
      (∀ a p, p ∈ 𝔻 → f (flow.deck a p) = traceJump ρ₀ U₀ q a (Z₂ p) + f p) ∧
      liftsForm 𝔻 pr₀ Z₁ Z₂ f := by
  have hH : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ Z₂ p :=
    fun _ hp => (flow.Z_smooth h v₂).contDiffAt (isOpen_ball.mem_nhds hp)
  have h₂ := fun a p (hp : p ∈ 𝔻) => flow.Z_deck h v₂ a hp
  obtain ⟨f,hf,hj⟩ := flow.trace_scalar hq hH h₂
  refine ⟨f,hf,hj,form_descends flow.sheets ?_ hH hf
    (fun a _ hp => flow.Z_deck h v₁ a hp) h₂ hj⟩
  exact fun y w hy => loc_injective h₄ (Y) false
    ((flow.affine_projection y).trans (hy.trans (flow.affine_projection w).symm))

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
