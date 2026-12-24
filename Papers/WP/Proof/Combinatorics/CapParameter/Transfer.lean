import Papers.WP.Proof.Coefficients.V5ActualBoundaryGraph.CapValue
import Mathlib.Analysis.Normed.Group.Tannery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
universe u v
namespace WP.V5.Stage1.CapParameter
open Set Filter WP.External
open WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.CapProductTails

/-- The actual SAME-G planar cap value tolerates an arbitrary moving full
length array when its real parameter tends to a fixed value, including the
critical endpoint. Neither coefficient/length convergence nor a desired
tail/error field is a premise. Only degrees one and two are asserted. -/
theorem actual_cap_value_parameter_transfer (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1≤p i) (hp2 : ∀ i, p i≤2)
    (L0 : ℝ) (hL0 : 0≤L0) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hL : ∀ j i t, Ls j i t∈Icc (0 : ℝ) L0)
    (xs : ℕ → ℝ) (x0 : ℝ) (hx : ∀ᶠ j in atTop, xs j∈Icc (0 : ℝ) xCritical)
    (hx0 : x0∈Icc (0 : ℝ) xCritical) (hlim : Tendsto xs atTop (𝓝 x0)) :
    Tendsto (fun j => capProductValue P G b p (Ls j) (xs j)-capProductValue P G b p (Ls j) x0)
      atTop (𝓝 (0 : ℝ)) := by
  obtain ⟨C,_hC,hcap⟩ := cap_product_real_majorant P G b p hp hp2 L0 hL0
  have hpoint (k : ℕ) : Tendsto (fun j =>
      PowerSeries.coeff k (capProductSeries P G b p (Ls j))*(xs j)^k-
        PowerSeries.coeff k (capProductSeries P G b p (Ls j))*x0^k) atTop (𝓝 (0 : ℝ)) := by
    have hbound : ∀ᶠ j in atTop,
        |PowerSeries.coeff k (capProductSeries P G b p (Ls j))|≤C*powerTail (-3/2) k/xCritical^k := by
      apply Eventually.of_forall
      intro j
      have hh := hcap (Ls j) (hL j) xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩ k
      have hpw := pow_pos Analysis.xCritical_pos_parameter k
      have hn : 0≤PowerSeries.coeff k (capProductSeries P G b p (Ls j)) :=
        nonneg_of_mul_nonneg_left hh.1 hpw
      rw [abs_of_nonneg hn]
      exact (le_div_iff₀ hpw).mpr hh.2
    have ht := bdd_le_mul_tendsto_zero' (C*powerTail (-3/2) k/xCritical^k) hbound
      (by simpa only [sub_self] using (hlim.pow k).sub_const (x0^k))
    apply ht.congr'
    exact Eventually.of_forall (fun j => by ring)
  have ht := tendsto_tsum_of_dominated_convergence
    ((powerTail_summable (-3/2) (by norm_num)).mul_left (2*C)) hpoint (by
      filter_upwards [hx] with j hxj
      intro k
      have ha := hcap (Ls j) (hL j) (xs j) hxj k
      have hb := hcap (Ls j) (hL j) x0 hx0 k
      calc
        ‖PowerSeries.coeff k (capProductSeries P G b p (Ls j))*(xs j)^k-
            PowerSeries.coeff k (capProductSeries P G b p (Ls j))*x0^k‖
          ≤ ‖PowerSeries.coeff k (capProductSeries P G b p (Ls j))*(xs j)^k‖+
            ‖PowerSeries.coeff k (capProductSeries P G b p (Ls j))*x0^k‖ := norm_sub_le _ _
        _ ≤ C*powerTail (-3/2) k+C*powerTail (-3/2) k := by
          rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha.1,abs_of_nonneg hb.1]
          exact add_le_add ha.2 hb.2
        _ = (2*C)*powerTail (-3/2) k := by ring)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hx] with j hxj
  have ha := cap_product_hasSum P G b p hp hp2 L0 hL0 (Ls j) (hL j) (xs j) hxj
  have hb := cap_product_hasSum P G b p hp hp2 L0 hL0 (Ls j) (hL j) x0 hx0
  rw [ha.summable.tsum_sub hb.summable,ha.tsum_eq,hb.tsum_eq]

end WP.V5.Stage1.CapParameter
