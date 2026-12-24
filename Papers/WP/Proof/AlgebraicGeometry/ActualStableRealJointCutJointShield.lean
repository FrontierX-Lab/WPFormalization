import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutJointTurns

/-! Common short words and invariance of the complementary cutoff under short rotations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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
local notation "M₀" => actualGeometricMarkingGroup (P₀)
local notation "C₀" => actualBorderedInversePrecompositionAction (P₀) 0 M₀
local notation "B₀" => MappingClass (P₀) M₀
local notation "Raw" => BorderedWP.MarkedRepresentation (P₀) 0
local notation "V" => RealModel (WP.dimension g n)
variable {p q : Fin n}


local notation "π₀" => forgetMarking (P₀) 0
open Surface.Realizable.Outside

theorem complement_near (p q : Fin n) (x : X₀) :
    ∀ᶠ y in 𝓝 x, ∀ w : curves (P₀) p q, distance y w.val ≤ 1 / 4 →
      distance x w.val < 1 / 2 := by
  obtain ⟨T,hT⟩ := nearby (actualWPPants g n h) p q x
  have hw (w : curves (P₀) p q) : ∀ᶠ y in 𝓝 x, distance y w.val ≤ 1 / 4 →
      distance x w.val < 1 / 2 := by
    by_cases h₀ : distance x w.val < 1 / 2
    · exact Eventually.of_forall fun _ _ => h₀
    filter_upwards [(distance_continuous w).continuousAt.eventually
      (lt_mem_nhds (by linarith : 1 / 4 < distance x w.val))] with y hy hy'
    exact (hy.not_ge hy').elim
  filter_upwards [hT,T.finite_toSet.eventually_all.mpr (fun w _ => hw w)] with y hy he w hb
  exact he w (hy w (by linarith)) hb

theorem avoid_short_turn {D : ReferencePants (R₀) (P₀) g} (F : ClassicalFNCoordinates D 0)
    (p q : Fin n) (y : X₀) (j : I₀) (hj : cuff D j y < 1 / 2) (t : ℝ)
    {f : ℝ → ℝ} (hf : ∀ r, 1 / 2 ≤ r → f r = 1) :
    avoid p q f ((π₀) (waistTurn F j t y)) = avoid p q f ((π₀) y) := by
  rw [avoid_eq,avoid_eq]
  refine finprod_congr ?_
  intro w
  by_cases hw : distance y w.val < 1 / 2
  · rw [distance_turn F (every_chart h) j y hj w hw]
  have hw' : 1 / 2 ≤ distance (waistTurn F j t y) w.val := by
    by_contra! he
    have hh := distance_turn F (every_chart h) j (waistTurn F j t y)
      (by rwa [waistTurn_cuff]) w he (-t)
    rw [← waistTurn_add,add_neg_cancel,waistTurn_zero] at hh
    exact hw (hh.trans_lt he)
  rw [hf _ hw',hf _ (le_of_not_gt hw)]

end Physical.Surgery
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
