import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanSignedTwists

/-! Twist before length gives the complex orientation for the negative cuff form. -/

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

namespace Surface

open Physical Physical.SmoothCurves Physical.Holonomy Physical.Holonomy.Goldman
open Physical.Holonomy.Goldman.Periods
open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ}
local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
    {D : ReferencePants G P g} (F : ClassicalFNCoordinates D 0)
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P 0}
    {x : RealModel (WP.dimension g n)}
local notation "X₀" => BorderedWP.MarkedClass P 0

def twist_first (d : ℕ) := ((interleave d).symm.trans
  (Equiv.sumComm (Fin d) (Fin d))).trans (ordered d)

theorem twist_first_even {d : ℕ} (i : Fin d) :
    twist_first d (even i) = ordered d (.inr i) := by
  change ordered d ((Equiv.sumComm _ _) ((interleave d).symm
    (interleave d (.inl i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem twist_first_odd {d : ℕ} (i : Fin d) :
    twist_first d (odd i) = ordered d (.inl i) := by
  change ordered d ((Equiv.sumComm _ _) ((interleave d).symm
    (interleave d (.inr i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

def oriented_coords (r : X₀) : V := fun j => coords F r (twist_first d₀ j)

theorem oriented_injective : Function.Injective (oriented_coords F) := by
  intro r t h
  apply (coords_measurable F).injective
  funext j
  obtain ⟨i,rfl⟩ := (twist_first d₀).surjective j
  exact congrFun h i

theorem oriented_continuous : Continuous (oriented_coords F) := by
  apply continuous_pi
  intro j
  obtain ⟨i,hi⟩ := (ordered d₀).surjective (twist_first d₀ j)
  simp only [oriented_coords,← hi]
  cases i with
  | inl k =>
    simp only [← split_length g n,coords,MeasurableEquiv.apply_symm_apply]
    exact (continuous_apply k).comp F.chart.continuous.subtype_val.fst
  | inr k =>
    simp only [← split_twist g n,coords,MeasurableEquiv.apply_symm_apply]
    exact (continuous_apply k).comp F.chart.continuous.subtype_val.snd

theorem oriented_smooth (h : ContDiffAt ℝ 1 (coords F ∘ m) x) :
    ContDiffAt ℝ 1 (oriented_coords F ∘ m) x :=
  contDiffAt_pi.mpr fun j => contDiffAt_pi.mp h (twist_first d₀ j)

theorem oriented_deriv (h : ContDiffAt ℝ 1 (coords F ∘ m) x) (v : V) (j : Fin (2 * d₀)) :
    fderiv ℝ (oriented_coords F ∘ m) x v j = fderiv ℝ (coords F ∘ m) x v (twist_first d₀ j) :=
  (phase_projection (oriented_smooth F h) j v).symm.trans (phase_projection h _ _)

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
