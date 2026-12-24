import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalInput
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalOutput
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalOverlap

/-! The two entire coordinate representatives of any marked biholomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Metric
open scoped Manifold ContDiff Topology
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open ComplexEtale ComplexEtale.Forget ComplexEtale.Forget.Fibre WP.Geometry.Prestable
local notation "G₀" => Spec (CommRingCat.of ℂ)

namespace Surface

open WP.Geometry.ComponentStability WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry.NonzeroProjectiveLine
open scoped WP.Geometry.NonzeroProjectiveLine
variable {n : ℕ} (hr : 2 < 2 * 0 + n) (C : StableMarkedCurveFamily G₀ 0 n)
variable [Smooth C.prestable.projection]

namespace Sphere


theorem loc_range (b : Bool) (x : Surface hr C) :
    (∃ z : ℂ, x = loc hr C b z) ↔ x ≠ loc hr C (!b) 0 := by
  cases b
  · constructor
    · rintro ⟨z, rfl⟩
      exact loc_ne hr C z
    · intro h
      exact (cover hr C x).resolve_right h
  · constructor
    · rintro ⟨z, rfl⟩ h
      by_cases hz : z = 0
      · subst z
        exact loc_ne hr C 0 h.symm
      · have hk := reciprocal hr C (inv_ne_zero hz)
        rw [inv_inv] at hk
        exact inv_ne_zero hz (loc_injective hr C false (hk.symm.trans h))
    · intro h
      rcases cover hr C x with ⟨z, rfl⟩ | he
      · have hz : z ≠ 0 := fun hz => h (congrArg (loc hr C false) hz)
        exact ⟨z⁻¹, (reciprocal hr C hz).symm⟩
      · exact ⟨0, he⟩

variable {C} {C' : StableMarkedCurveFamily G₀ 0 n} [Smooth C'.prestable.projection]
variable (e : PointedEquiv hr C C')

def reverse : PointedEquiv hr C' C :=
  ⟨e.val.symm, fun j => by rw [← e.property j, e.val.symm_apply_apply]⟩

def chartwise (b : Bool) (z : ℂ) : ℂ := read hr C' b (e.val (loc hr C b z))

theorem base (b : Bool) : e.val (loc hr C b 0) = loc hr C' b 0 := by
  cases b
  · rw [loc_zero, loc_zero, e.property]
  · rw [loc_infty, loc_infty, e.property]

theorem chartwise_zero (b : Bool) : chartwise hr e b 0 = 0 := by
  rw [chartwise, base, read_loc]

theorem chartwise_one : chartwise hr e false 1 = 1 := by
  have h : e.val (loc hr C false 1) = loc hr C' false 1 := by
    rw [loc_one, loc_one, e.property]
  rw [chartwise, h, read_loc]

theorem chartwise_spec (b : Bool) (z : ℂ) :
    loc hr C' b (chartwise hr e b z) = e.val (loc hr C b z) := by
  have hn : e.val (loc hr C b z) ≠ loc hr C' (!b) 0 := by
    rw [← base hr e (!b)]
    exact fun h => (loc_range hr C b _).mp ⟨z, rfl⟩ (e.val.injective h)
  obtain ⟨w, hw⟩ := (loc_range hr C' b _).mpr hn
  rw [chartwise, hw, read_loc]

theorem chartwise_left (b : Bool) (z : ℂ) :
    chartwise hr (reverse hr e) b (chartwise hr e b z) = z := by
  rw [chartwise, chartwise_spec]
  change read hr C b (e.val.symm (e.val _)) = _
  rw [e.val.symm_apply_apply, read_loc]

theorem chartwise_diff (b : Bool) : Differentiable ℂ (chartwise hr e b) := by
  intro x
  have h₁ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ e.val (loc hr C b x) :=
    (e.val.contMDiff _).of_le (by simp)
  have h₂ : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (read hr C' b) (e.val (loc hr C b x)) := by
    rw [← chartwise_spec]
    exact read_analytic _ _ _ _
  have hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (chartwise hr e b) x :=
    ((h₂.comp _ h₁).comp x (loc_analytic hr C b x))
  exact (contMDiffAt_iff_contDiffAt.mp hd).differentiableAt (by simp)

theorem chartwise_reciprocal (z : ℂ) (hz : z ≠ 0) :
    chartwise hr e true z⁻¹ = (chartwise hr e false z)⁻¹ := by
  have hx : chartwise hr e false z ≠ 0 := by
    intro he
    have h := chartwise_left hr e false z
    rw [he, chartwise_zero] at h
    exact hz h.symm
  apply loc_injective hr C' true
  rw [chartwise_spec, reciprocal hr C hz, reciprocal hr C' hx, chartwise_spec]

end Sphere

end Surface

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
