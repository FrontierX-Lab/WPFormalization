import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowPeriodCompatible
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPFlowScalar
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPResiduePeriod

/-! Each labelled cusp reads the actual primitive for arbitrary real directions. -/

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

variable {q : Deck (Subtype.val (actualWPReference g n hr)) → ℝ}
local notation "rₜ" t:max => residue ρ₀ U₀ V₀ q (ConjClasses.mk (Gₜ t))
local notation "p₀" => 2 * (π : ℂ) * Complex.I

theorem actual_jump (hq : cup ρ₀ U₀ V₀ = diff q)
    (hj : ∀ a p, p ∈ 𝔻 → f (flow.deck a p) = traceJump ρ₀ U₀ q a (Z₂ p) + f p)
    (t : Fin n) (b : ℂ → ℂ) (R : ℝ)
    (hb : ∀ v : ℂ, v.re < R → b v ∈ 𝔻 ∧ b (v + p₀) = flow.deck (Gₜ t) (b v)) :
    ∃ X : Mat, ∀ v : ℂ, v.re < R →
      renormalized X (Z₂ ∘ b) (f ∘ b) (v + p₀) = renormalized X (Z₂ ∘ b) (f ∘ b) v + rₜ t := by
  have he : Peripheral (P₄) (Gₜ t) := ⟨t,1,Or.inl (by simp)⟩
  obtain ⟨X,hx⟩ := peripheral_velocity flow.regular v₁ he
  obtain ⟨Y',hy⟩ := peripheral_velocity flow.regular v₂ he
  refine ⟨X,fun v hv => ?_⟩
  obtain ⟨hm,hd⟩ := hb v hv
  have ht := traceJump_end (velocity_cocycle flow.regular v₁)
    (velocity_cocycle flow.regular v₂) hq hx hy (Z₂ (b v))
  simp only [renormalized, Function.comp_apply,hd]
  rw [hj _ _ hm, flow.Z_deck h v₂ _ hm, ht]
  ring

end Drop.Genus
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
