import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPLeafMarkedLog


/-! All deck transformations act on the actual moving leaf with their own word velocity. -/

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

open scoped MatrixGroups UpperHalfPlane Matrix.Norms.Elementwise
open WP.V5.Spectral.FilledWeightCocycle

theorem calibrated_word (a : W₄) {b : B → ℂ} (hb : AnalyticAt ℂ b (c₄ u, z))
    (hg : ∀ᶠ y in 𝓝 (c₄ u, z), RegularMap (flow.plane ∘ leafMove b) y) (v : V₄) :
    let g := flow.plane ∘ leafMove b
    let h := flow.wordPlane a ∘ leafMove b
    Jet (markedPath J₄ h (c₄ u) (c₄ v) z)
      (velocity flow.regular v a +
        act ((flow.f u).val.hom a) (markedCurrent J₄ g (c₄ u) (c₄ v) z)) := by
  let g := flow.plane ∘ leafMove b
  let h := flow.wordPlane a ∘ leafMove b
  let α := fun x => (flow.f ((c₄).symm x)).val.hom a
  have he : ∀ᶠ q in 𝓝 (c₄ u, z), ∃ A : SL(2, ℝ), proj A = α q.1 ∧
      fibreMap h q =ᶠ[𝓝 q.2] mobiusComplex A ∘ fibreMap g q := by
    have ht : AnalyticAt ℂ (leafMove b) (c₄ u, z) := analyticAt_fst.prod hb
    filter_upwards [hb.eventually_analyticAt, ht.continuousAt.eventually
      (flow.word_mobius a (b (c₄ u, z)))] with q hq hh
    obtain ⟨A, ha, hA⟩ := hh
    have hd : AnalyticAt ℂ (fibreMap b q) q.2 := hq.comp (analyticAt_const.prod analyticAt_id)
    exact ⟨A, ha, hd.continuousAt.eventually hA⟩
  have hh := markedPath_change J₄ (a := α) (h := h) hg he (c₄ v)
  obtain ⟨_, hw⟩ := marked_current J₄ hg
  let γ := fun t : ℝ => u + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add u)
  have ht : γ 0 = u := by simp [γ]
  have hj := (velocity_along flow.regular γ ht hd a).mul (hw (c₄ v)).1
  rw [Function.comp_apply, ht] at hj
  apply hj.congr
  filter_upwards [hh] with t h'
  simpa [Function.comp_def, γ, α, h] using h'.symm


end Drop
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
