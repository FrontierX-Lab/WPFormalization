import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGaugeStrip
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutLiftTurn
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutTurnSum

/-! A simultaneous lift of any waist rotation in the regular physical chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Physical.Surgery
open WP.V5.Local.BorderedWP
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal
open Holonomy.Goldman.Periods Origin Origin.Observation
open scoped UpperHalfPlane MatrixGroups
open ComplexEtale.Forget
open Collision
open Surface.Realizable Physical.Surgery ShortExit
open WP.Geometry.HyperbolicGaps.Normal.BasedPair WP.V5.Local.CoreMarking
variable {g n : ℕ} (h : 2 < 2 * g + n)
local notation "P₀" => actualWPPeripheral g n h
local notation "R₀" => actualWPReference g n h
local notation "X₀" => BorderedWP.MarkedClass (P₀) 0
local notation "I₀" => Fin (WP.dimension g n)
local notation "U₀" => BorderedWP.Moduli (P₀) 0

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
open Boundary
variable {p q : Fin n} {x : RealModel (WP.dimension g n)}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass (actualWPPeripheral g n h) 0}



theorem lift_waist {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    (hc : ContDiffAt ℝ 1 (coords F ∘ m) x) (Ω : Alt d₀ 2)
    (he : ∀ v w, Ω ![v, w] = cuffPairing F m x v w) (hn : liouville Ω ≠ 0)
    (i : I₀) :
    ∃ (τ : V) (c : ℝ → V), τ ≠ 0 ∧ c 0 = x ∧ HasDerivAt c τ 0 ∧
      (∀ᶠ t in 𝓝 0, m (c t) = waistTurn F i t (m x)) ∧
      (∀ j, fderiv ℝ (cuff D j ∘ m) x τ = 0) ∧
      ∀ v, Ω ![τ,v] = -(cuff D i (m x) * fderiv ℝ (cuff D i ∘ m) x v) := by
  obtain ⟨τ,c,hz,hd,ht,ha⟩ := lift_turn hc (cuff_rank F hc _ he hn) i
  have hl : 0 < cuff D i (m x) := by
    rw [← chart_length F]
    exact (F.chart _).property _
  let A := fderiv ℝ (coords F ∘ m) x
  have hb : A τ = cuff D i (m x) • twist i := by
    rw [show A τ = _ from ha,generatorAt_apply]
    exact congrArg (fun a : ℝ => a • twist i) (coords_cuff F i _)
  refine ⟨τ,c,?_,hz,hd,?_,?_,?_⟩
  · rintro rfl
    have hh := congrFun hb (ordered d₀ (.inr i))
    apply hl.ne
    simpa [twist,frame_apply,Pi.basisFun_apply] using hh
  · filter_upwards [ht] with t h₁
    apply (coords_measurable F).injective
    rw [turn_in_chart]
    exact h₁
  · intro j
    rw [cuff_derivative F m j (hc.differentiableAt one_ne_zero),split_length]
    change A τ _ = 0
    rw [hb]
    simp [twist,frame_apply,Pi.basisFun_apply]
  intro v
  rw [pull_waist F hc Ω he,cuff_derivative F m i (hc.differentiableAt one_ne_zero),
    split_length]
  change waistForm d₀ (A ∘ ![τ, v]) = _
  rw [show A ∘ ![τ, v] = ![A τ, A v] by funext j; fin_cases j <;> rfl]
  rw [show A τ = _ from ha,generatorAt_apply,moment_contraction,
    (moment_deriv i _).fderiv]
  rw [smul_apply,smul_eq_mul,Function.comp_apply]
  rw [show coords F (m x) (ordered d₀ (.inl i)) = cuff D i (m x) from coords_cuff F i _]
  rfl

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
