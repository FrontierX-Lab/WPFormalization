import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckPackedArea
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Papers.WP.Proof.Geometry.ParabolicThinCoverage
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPSurfaceAll

/-! A long metric interval forces a small primitive mover at bounded distance. -/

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

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable


open OrbitSurface Metric
variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π₀" => OrbitSurface.projection Γ
local notation "μ₀" => OrbitSurface.area Γ

open WP.Geometry.HyperbolicCompactCore WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Topology.StandardOrientable
open Axial.PrimitiveRoots
local notation "SL₂" => SL(2, ℝ)

def basicMotion (d : Γ) : Prop :=
  d ∈ primitiveParabolics Γ ∨
  (2 < |Matrix.trace d.val.val| ∧ ∀ c : Γ, ∀ k : ℕ, 2 ≤ k → c ^ k ≠ d)

theorem primitive_step {d : Γ} (hd : d ≠ 1) (z : ℍ) {r : ℝ}
    (hm : dist z (d • z) < 2 * r) :
    ∃ c : Γ, basicMotion Γ c ∧ dist z (c • z) < 2 * r := by
  rcases (abs_trace_ge_two_of_mem Γ d.val d.property).eq_or_lt with hq|hq
  · obtain ⟨c,hc,hc'⟩ :=
      primitive_cusp_covers_parabolic_small_mover Γ d hd hq.symm r z hm
    exact ⟨c,Or.inl hc,hc'⟩
  obtain ⟨c,k,hk,hc,hc',rfl,_⟩ := exists_primitive_root Γ d hq
  exact ⟨c,Or.inr ⟨hc',hc⟩,(hyperbolic_displacement_le_pow c hc' k hk z).trans_lt hm⟩

theorem find_small_step (hf : μ₀ univ ≠ ⊤) {N : ℕ} {r : ℝ} (hr : 0 < r)
    (hn : (μ₀ univ).toReal < N * (2 * Real.pi * (Real.cosh r - 1)))
    (z w : ℍ) (hw : N * (2 * r) ≤ dist (π₀ z) (π₀ w)) :
    ∃ v : ℍ, dist z v ≤ N * (2 * r) ∧
      ∃ c : Γ, basicMotion Γ c ∧ dist v (c • v) < 2 * r := by
  have hb (i : Fin N) : i.val * (2 * r) ≤ N * (2 * r) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) (by positivity)
  choose v hv he using fun i => distance_sample Γ z w (by positivity) ((hb i).trans hw)
  by_contra h
  apply hn.not_ge
  apply packed_area Γ hf z v hr hv
  intro i d hd
  by_contra! hm
  exact h ⟨v i,(he i).trans_le (hb i),primitive_step Γ hd _ hm⟩

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods.Filling

theorem uniform_steps {g n : ℕ} (h : 2 < 2 * g + n) {r : ℝ} (hr : 0 < r) :
    ∃ D : ℝ, ∀ (ρ : BorderedWP.MarkedRepresentation (actualWPPeripheral g n h) 0)
      (C : Physical.Object g n) (_ : Smooth C.prestable.projection) (_ : UniformizedBy h C ρ),
      let G := linearGroup (markedImage ρ)
      ∀ z w : ℍ, D ≤ dist (OrbitSurface.projection G z) (OrbitSurface.projection G w) →
        ∃ v : ℍ, dist z v ≤ D ∧ ∃ c : G, basicMotion G c ∧ dist v (c • v) < 2 * r := by
  have hp := Real.one_lt_cosh.mpr hr.ne'
  let B : ℝ := 2 * (((n : ℝ) - (2 - 2 * (g : ℝ))) * Real.pi)
  have hc : 0 < 2 * Real.pi * (Real.cosh r - 1) := by positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (B / (2 * Real.pi * (Real.cosh r - 1)))
  refine ⟨N * (2 * r), fun ρ C _ e => ?_⟩
  apply find_small_step _ (finite_area ρ) hr (N := N)
  have he := image_area ρ
  rw [← singularEuler_homeomorph e.choose.toHomeomorph, singular_euler h C] at he
  push_cast at he
  exact (show ((OrbitSurface.area (linearGroup (markedImage ρ)) univ).toReal) = B by
    unfold B; linarith).trans_lt ((div_lt_iff₀ hc).mp hN)


end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
