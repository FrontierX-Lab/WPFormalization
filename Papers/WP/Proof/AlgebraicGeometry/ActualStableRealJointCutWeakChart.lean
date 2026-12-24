import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakIntegral

/-! Stokes for arbitrary scalar tests in an open model chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Filter MeasureTheory Metric Set ContinuousAlternatingMap
open scoped Topology ContDiff Convolution
open WP.Geometry.Cohomology WP.External
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak

open ComplexEtale Surface.Degree
variable {d k l : ℕ}
local notation "E" => RealModel d
local notation "W" => actualRealContinuousWedge

variable {x : RealModel d} {a b : RealModel d → Alt d k} {A B : RealModel d → Alt d (k + 1)}


theorem chart_zero {U : Set E} (ho : IsOpen U)
    (h : ∀ y ∈ U, Differentials a A y) {χ : E → ℝ}
    (hχ : Test χ U) (v : Fin (k + 1) → E) :
    (∫ y, tested χ a A y v) = 0 := by
  refine cover_test hχ (fun g => (∫ y, tested g a A y v) = 0) ?_ ?_ ?_
  · have ht (y) : tested 0 a A y = 0 := tested_off (by simp)
    simp [ht]
  · intro f g hf hg h₁ h₂
    have he (y) : tested (f + g) a A y v = tested f a A y v + tested g a A y v := by
      rw [tested, fderiv_add (hf.1.differentiable (by simp) _) (hg.1.differentiable (by simp) _),
        Pi.add_apply, add_smul, tested, tested]
      simp only [ContinuousAlternatingMap.add_apply, realModelOneWedge_apply, _root_.add_apply,
        add_smul, smul_add, Finset.sum_add_distrib]
      abel
    simp_rw [he]
    rw [integral_add (tested_integrable hf h v) (tested_integrable hg h v), h₁, h₂, add_zero]
  intro y hy
  obtain ⟨_, _, f, hs, ht⟩ := h y hy
  obtain ⟨V, he, hv, hy'⟩ := _root_.mem_nhds_iff.mp ((ho.eventually_mem hy).and ht)
  exact ⟨V, hv, hy', (fun _ hz => (he hz).1),
    fun g hg => local_zero hg (fun _ hz => h _ (he hz).1) v f hs (fun _ hz => (he hz).2)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Weak
