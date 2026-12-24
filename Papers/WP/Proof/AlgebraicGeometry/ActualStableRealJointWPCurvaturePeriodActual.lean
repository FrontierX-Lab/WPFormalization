import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePeriodDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPCurvaturePeriodStokes
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSphereManyTail

/-! The native trace is minus the sum of actual peripheral residues. -/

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

variable {q : Deck (Subtype.val (actualWPReference 0 (qₙ + 3) (stable_count qₙ))) → ℝ}
local notation "rₜ" t:max => residue ρ₀ U₀ V₀ q (ConjClasses.mk (Gₜ t))
local notation "p₀" => 2 * (π : ℂ) * Complex.I

include hx in
theorem actual_period (hq : cup ρ₀ U₀ V₀ = diff q)
    (hj : ∀ a p, p ∈ 𝔻 → f (flow.deck a p) = traceJump ρ₀ U₀ q a (Z₂ p) + f p)
    (hl : liftsForm 𝔻 pr₀ Z₁ Z₂ f) (hf : ∀ p ∈ 𝔻, ContDiffAt ℝ ∞ f p)
    (t : Fin (qₙ + 3)) (ht : (S.disk k).point 0 = (Y).prestable.marks t) :
    ∃ ε > 0, Tendsto (fun m : ℕ => ∫ w in ball (0 : ℂ) ε,
      Plane.exterior (annulus (m + 1)) (traceOn 𝔻 pr₀ (pm k) Z₁ Z₂ f) w) atTop (𝓝 (rₜ t)) := by
  obtain ⟨b,R,hb,hg⟩ := lift_trace_tail flow h hx S k t ht
  obtain ⟨X,hX⟩ := actual_jump flow v₁ v₂ f h hq hj t b R
    (fun v hv => ⟨(hb v hv).2.1,(hb v hv).2.2.2⟩)
  have hs (s : V₄) (p : ℂ) (hp : p ∈ 𝔻) : ContDiffAt ℝ ∞ (flow.Z h s) p :=
    (flow.Z_smooth h s).contDiffAt (isOpen_ball.mem_nhds hp)
  refine trace_period hl (hs v₁) (hs v₂) hf ?_ hX ?_
  · intro v hv
    refine ⟨(hb v hv).1,(hb v hv).2.1,?_⟩
    exact (near_half hv).mono fun w hw => (hb w hw).2.2.1
  · intro Z hZ
    obtain ⟨s,rfl⟩ : ∃ s : V₄, Z = flow.Z h s ∘ b := by
      rcases List.mem_cons.mp hZ with h₁|h₂
      · exact ⟨v₁,h₁⟩
      · exact ⟨v₂,List.mem_singleton.mp h₂⟩
    obtain ⟨C,hC,r,hr⟩ := hg s
    exact ⟨C,3,r,hC,hr⟩

include h in
theorem actual_native_trace (hq : cup ρ₀ U₀ V₀ = diff q) :
    nativeTrace hx S e₀ r₀ = -∑ t, rₜ t := by
  obtain ⟨f,hf,hj,hl⟩ := actual_descent flow v₁ v₂ h hq
  have hs (s : V₄) (p : ℂ) (hp : p ∈ 𝔻) : ContDiffAt ℝ ∞ (flow.Z h s) p :=
    (flow.Z_smooth h s).contDiffAt (isOpen_ball.mem_nhds hp)
  exact trace_stokes flow hx S v₁ v₂ Z₁ Z₂ f hl (actual_charts flow hx S v₁ v₂ h)
    (hs v₁) (hs v₂) hf (fun t => rₜ t) (fun a => actual_period flow hx S a v₁ v₂ f h hq hj hl hf)

end Drop.Several
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
