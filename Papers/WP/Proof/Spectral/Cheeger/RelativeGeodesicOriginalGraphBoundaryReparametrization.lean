import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicOriginalContourOrientation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! On an original graph chart the boundary flux has exactly the written
curve orientation after the signed one-dimensional change of variables. -/

noncomputable section
set_option autoImplicit false
open Function MeasureTheory Set
open scoped Interval

namespace WP.Spectral.RelativeGeodesic

private theorem integral_eq_on_original_support_interval (F : ℝ → ℝ) (a b : ℝ)
    (h : ∀ t ∉ uIcc a b, F t = 0) :
    (∫ t : ℝ, F t) = ∫ t in uIcc a b, F t := by
  rw [← integral_indicator measurableSet_uIcc]
  congr 1
  funext t
  by_cases ht : t ∈ uIcc a b
  · exact (indicator_of_mem ht _).symm
  · rw [indicator_of_notMem ht,h t ht]

/-- A compactly supported graph boundary integral equals the same flux
in the original regular contour parameter, with the exact endpoint
orientation of its horizontal coordinate. -/
theorem oriented_graph_flux_eq_original_parameter_integral
    (g θ : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hθ : ContDiff ℝ 1 θ)
    (q : ℝ → ℝ × ℝ) (hq : ContDiff ℝ 1 q)
    (a b : ℝ) (hab : a < b)
    (hGraph : ∀ t ∈ Icc a b, q t = (θ t,g (θ t)))
    (A B W : ℝ × ℝ → ℝ) (hA : Continuous A) (hB : Continuous B) (hW : Continuous W)
    (hSupport : ∀ u ∉ uIcc (θ a) (θ b), W (u,g u) = 0) :
    (∫ u : ℝ, W (u,g u) * (A (u,g u) + deriv g u * B (u,g u))) =
      (if θ a ≤ θ b then 1 else -1 : ℝ) *
        ∫ t in a..b, W (q t) * ((deriv q t).1 * A (q t) + (deriv q t).2 * B (q t)) := by
  let L (u : ℝ) := (u,g u)
  let F (u : ℝ) := W (L u) * (A (L u) + deriv g u * B (L u))
  let J (t : ℝ) := W (q t) * ((deriv q t).1 * A (q t) + (deriv q t).2 * B (q t))
  have hL : Continuous L := continuous_id.prodMk hg.continuous
  have hF : Continuous F := (hW.comp hL).mul
    ((hA.comp hL).add (hg.continuous_deriv_one.mul (hB.comp hL)))
  have hSupp (u : ℝ) (hu : u ∉ uIcc (θ a) (θ b)) : F u = 0 := by
    change W (u,g u) * _ = 0
    rw [hSupport u hu,zero_mul]
  have hJ (t : ℝ) (ht : t ∈ uIcc a b) : F (θ t) * deriv θ t = J t := by
    have ht' : t ∈ Icc a b := by rwa [uIcc_of_le hab.le] at ht
    have hUnique := uniqueDiffOn_Icc hab t ht'
    have hθ' := (hθ.differentiable one_ne_zero t).hasDerivAt
    have hg' := (hg.differentiable one_ne_zero (θ t)).hasDerivAt.comp t hθ'
    have hq' := (hq.differentiable one_ne_zero t).hasDerivAt
    have hProd := hθ'.prodMk hg'
    have hEq : EqOn q (fun u => (θ u,(g ∘ θ) u)) (Icc a b) := hGraph
    have hDer : deriv q t = (deriv θ t,deriv g (θ t) * deriv θ t) :=
      (hq'.hasDerivWithinAt.derivWithin hUnique).symm.trans
        ((derivWithin_congr hEq (hEq ht')).trans (hProd.hasDerivWithinAt.derivWithin hUnique))
    change W (L (θ t)) * (A (L (θ t)) + deriv g (θ t) * B (L (θ t))) * deriv θ t =
      W (q t) * ((deriv q t).1 * A (q t) + (deriv q t).2 * B (q t))
    rw [hDer,hGraph t ht']
    change W (L (θ t)) * (A (L (θ t)) + deriv g (θ t) * B (L (θ t))) * deriv θ t =
      W (L (θ t)) * (deriv θ t * A (L (θ t)) + (deriv g (θ t) * deriv θ t) * B (L (θ t)))
    ring
  have hSub : (∫ t in a..b, J t) = ∫ u in θ a..θ b, F u := by
    have hc := intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
      (fun t _ => (hθ.differentiable one_ne_zero t).hasDerivAt)
      hθ.continuous_deriv_one.continuousOn hF.continuousOn
    exact (intervalIntegral.integral_congr fun t ht => (hJ t ht).symm).trans hc
  change (∫ u : ℝ, F u) = _ * ∫ t in a..b, J t
  rw [integral_eq_on_original_support_interval F (θ a) (θ b) hSupp,hSub]
  by_cases he : θ a ≤ θ b
  · simp only [he,if_true,one_mul,uIcc_of_le he,integral_Icc_eq_integral_Ioc,intervalIntegral.integral_of_le he]
  · have he' : θ b ≤ θ a := le_of_not_ge he
    simp only [he,if_false,neg_one_mul]
    rw [uIcc_of_ge he',integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le he',intervalIntegral.integral_symm]

end WP.Spectral.RelativeGeodesic
