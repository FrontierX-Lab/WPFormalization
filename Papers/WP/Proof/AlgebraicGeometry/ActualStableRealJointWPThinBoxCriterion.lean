import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinRectangles

/-! Small positive rectangles determine the full primitive boundary relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory

theorem physical_of_box (h : BoxTests) : PhysicalTests := by
  intro g n hg hn L hL hp hs
  let F : ℝ → Fin n → ℝ := fun t j => t * L j
  have ha (x : ℝ) (j : Fin n) : AnalyticAt ℝ (fun t => F t j) x :=
    analyticAt_id.mul analyticAt_const
  have hb : AnalyticOnNhd ℝ (fun t => (V) g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).2
  have hc : AnalyticOnNhd ℝ (fun t => boundaryValue g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).1
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, F t i < ShortExit.bound ∧ F t i < 1 / 2 := by
    rw [Filter.eventually_all]
    intro i
    have hu : Continuous (fun t => F t i) := continuous_id.mul continuous_const
    exact hu.continuousAt.eventually (Iio_mem_nhds (by simpa [F] using ShortExit.bound_pos))
      |>.and (hu.continuousAt.eventually (Iio_mem_nhds (by norm_num [F])))
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), (V) g n (F t) = boundaryValue g n (F t) := by
    filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hi
    have ht' : 0 < t := hi
    exact box_small h hg hn (F t) (fun i => mul_nonneg ht'.le (hL i))
      (by rw [show active (F t) = _ from active_scale ht' L]; exact hp)
      (by rw [show active (F t) = _ from active_scale ht' L]; exact hs)
      (fun i => (ht i).1) (fun i => (ht i).2)
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨z,h₀,hrz⟩ := exists_between (show (0 : ℝ) < r from hr)
  have hv := hb.eq_of_eventuallyEq hc (Filter.eventually_of_mem (Ioo_mem_nhds h₀ hrz)
    (fun _ ht => he ht))
  rw [Numerical.volume topologicalPsiTheory hn (show Stable g n by unfold Stable; omega) L hL]
  simpa [F] using congrFun hv 1

theorem box_iff : Descendant.PrimitiveBoundary ↔ BoxTests := by
  constructor
  · intro h g n hg _ q _ _ _ hq _ _
    exact box_congr (fun L => measured_iff.mpr (primitive_iff.mp h) g n L
      (by unfold Stable; omega)) q hq 0 (fun _ => le_rfl)
  exact fun h => physical_iff.mpr (physical_of_box h)

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
