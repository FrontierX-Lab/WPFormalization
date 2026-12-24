import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinInterval

/-! Recover each sparse ray from one short cuff at shrinking ambient lengths. -/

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

theorem cap_axis_iff (hs : 2 < 2 * g + n) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) :
    CapTest hs i L ↔ ∀ x : ℝ, 0 ≤ x →
      (actualWPModuliMeasure g n (Function.update L i x) univ).toReal =
        boundaryValue g n (Function.update L i x) := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := analytic_axis g i L
    have hv := ShortExit.recover_weighted hb ha (by
      filter_upwards [h,self_mem_nhdsWithin] with R he hR
      rw [interval_eq hs i L hL R (le_of_lt hR),cap_mass] at he
      exact he)
    intro x hx
    exact (Numerical.volume _ (Nat.zero_lt_of_lt i.isLt) hs _
      (update_nonneg hL i hx)).trans (congrFun hv x)
  intro h
  filter_upwards [self_mem_nhdsWithin] with R hR
  rw [cap_mass]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (le_of_lt hR)]
  exact fun x hx => congrArg (x * ·) (h x hx.1)

theorem ray_recover (hs : 2 < 2 * g + n) (hn : 0 < n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ i, CapTest hs i (fun j => t * L j)) :
    (actualWPModuliMeasure g n L univ).toReal = boundaryValue g n L := by
  let F : ℝ → Fin n → ℝ := fun t j => t * L j
  have ha (x : ℝ) (j : Fin n) : AnalyticAt ℝ (fun t => F t j) x :=
    analyticAt_id.mul analyticAt_const
  have hb : AnalyticOnNhd ℝ (fun t => (V) g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).2
  have hc : AnalyticOnNhd ℝ (fun t => boundaryValue g n (F t)) univ :=
    fun x _ => (ShortExit.analytic_values g F x (ha x)).1
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have ht (t : ℝ) (ht : t ∈ Ioo 0 r) : (V) g n (F t) = boundaryValue g n (F t) := by
    obtain ⟨i,hi⟩ := he ht
    have hp (j : Fin n) : 0 ≤ F t j := mul_nonneg ht.1.le (hL j)
    rw [← Numerical.volume _ hn hs _ hp]
    have hv := (cap_axis_iff hs i (F t) hp).mp hi (F t i) (hp i)
    rw [Function.update_eq_self] at hv
    exact hv
  obtain ⟨z,h₀,hrz⟩ := exists_between (show (0 : ℝ) < r from hr)
  have hv := hb.eq_of_eventuallyEq hc (Filter.eventually_of_mem (Ioo_mem_nhds h₀ hrz) ht)
  rw [Numerical.volume topologicalPsiTheory hn hs L hL]
  simpa [F] using congrFun hv 1

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
