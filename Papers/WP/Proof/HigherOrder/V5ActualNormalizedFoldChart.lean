import Papers.WP.Proof.HigherOrder.V5ActualGlobalNormalizers
import Papers.WP.Proof.HigherOrder.V5GaussianFoldRescaling

set_option maxHeartbeats 1800000
noncomputable section
namespace WP.HigherOrder.V5
open Set Filter WP.Analysis
open scoped Topology

def ActualGaussianUnits.parameterDomain {d : ℝ} (F : ActualGaussianUnits d) : Set ℂ :=
  {Y | (y₀:ℂ)-Y ∈ F.domain}

def ActualGaussianUnits.inverseVariance {d : ℝ} (F : ActualGaussianUnits d) (Y : ℂ) : ℂ :=
  ((y₀:ℂ)-Y)^2*F.L ((y₀:ℂ)-Y)

def ActualGaussianUnits.mean {d : ℝ} (F : ActualGaussianUnits d) (Y : ℂ) : ℂ :=
  F.kernel.psiUnit ((y₀:ℂ)-Y)*F.L ((y₀:ℂ)-Y)

def ActualGaussianUnits.inverseDensity {d : ℝ} (F : ActualGaussianUnits d) (Y : ℂ) : ℂ :=
  ((y₀:ℂ)-Y)^2/F.kernel.psiUnit ((y₀:ℂ)-Y)

lemma ActualGaussianUnits.parameterDomain_open {d : ℝ} (F : ActualGaussianUnits d) :
    IsOpen F.parameterDomain := F.domain_open.preimage (continuous_const.sub continuous_id)

lemma ActualGaussianUnits.parameterDomain_cover (a : ℝ) (F : ActualGaussianUnits (y₀-a))
    (Y : ℝ) (hY : Y ∈ Icc a y₀) : (Y:ℂ) ∈ F.parameterDomain := by
  change (y₀:ℂ)-(Y:ℂ) ∈ F.domain
  rw [←Complex.ofReal_sub]
  exact F.domain_cover (y₀-Y) ⟨sub_nonneg.mpr hY.2,sub_le_sub_left hY.1 y₀⟩

lemma ActualGaussianUnits.normalizers_analytic {d : ℝ} (F : ActualGaussianUnits d) :
    AnalyticOnNhd ℂ F.inverseVariance F.parameterDomain ∧
    AnalyticOnNhd ℂ F.mean F.parameterDomain ∧
    AnalyticOnNhd ℂ F.inverseDensity F.parameterDomain := by
  have hLP (Y : ℂ) (hY : Y ∈ F.parameterDomain) :
      AnalyticAt ℂ (fun Y => F.L ((y₀:ℂ)-Y)) Y :=
    (F.L_analytic _ hY).comp (analyticAt_const.sub analyticAt_id)
  have hPP (Y : ℂ) (hY : Y ∈ F.parameterDomain) :
      AnalyticAt ℂ (fun Y => F.kernel.psiUnit ((y₀:ℂ)-Y)) Y :=
    (F.psi_analytic _ hY).comp (analyticAt_const.sub analyticAt_id)
  refine ⟨(fun Y hY => ((analyticAt_const.sub analyticAt_id).pow 2).mul (hLP Y hY)),
    (fun Y hY => (hPP Y hY).mul (hLP Y hY)),?_⟩
  intro Y hY
  apply ((analyticAt_const.sub analyticAt_id).pow 2).div (hPP Y hY)
  exact ne_of_apply_ne Complex.re (ne_of_gt (F.positive _ hY).2.2.2.1)

lemma ActualGaussianUnits.normalizers_critical {d : ℝ} (F : ActualGaussianUnits d) :
    F.inverseVariance y₀=0 ∧
    F.mean y₀=((5/2:ℝ)*y₀/Real.sqrt (5*y₀^2):ℂ) ∧ F.inverseDensity y₀=0 := by
  refine ⟨by simp only [ActualGaussianUnits.inverseVariance,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_mul],?_,
    by simp only [ActualGaussianUnits.inverseDensity,sub_self,zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div]⟩
  dsimp only [ActualGaussianUnits.mean]
  rw [sub_self,F.kernel.psiUnit_zero,F.L_zero]
  push_cast
  ring

lemma ActualGaussianUnits.normalizers_physical (a : ℝ) (ha : 0 < a)
    (F : ActualGaussianUnits (y₀-a)) (Y : ℝ) (hY : Y ∈ Ico a y₀) :
    F.inverseVariance Y=((Real.sqrt (euler Psi (XR Y)))⁻¹:ℝ) ∧
    F.mean Y=(Psi (XR Y)/Real.sqrt (euler Psi (XR Y)):ℝ) ∧
    F.inverseDensity Y=((Psi (XR Y))⁻¹:ℝ) := by
  let δ : ℝ := y₀-Y
  have hδ : δ ∈ Ioo (0:ℝ) y₀ := ⟨sub_pos.mpr hY.2,sub_lt_self _ (ha.trans_le hY.1)⟩
  have hδD : (δ:ℂ) ∈ F.domain := F.domain_cover δ ⟨hδ.1.le,sub_le_sub_left hY.1 y₀⟩
  have ht := F.normalization δ hδ hδD
  have hback : y₀-δ=Y := sub_sub_cancel y₀ Y
  have hδcast : (y₀:ℂ)-(Y:ℂ)=(δ:ℂ) := by simp only [δ,Complex.ofReal_sub]
  refine ⟨?_,?_,?_⟩
  · simpa only [ActualGaussianUnits.inverseVariance,hδcast,hback] using ht.1
  · simpa only [ActualGaussianUnits.mean,hδcast,hback] using ht.2
  · dsimp only [ActualGaussianUnits.inverseDensity]
    rw [hδcast,critical_units_full_psi_physical F.kernel F.physical δ hδ,hback]
    push_cast
    have hδn : (δ:ℂ) ≠ 0 := by exact_mod_cast hδ.1.ne'
    field_simp

/-- Actual standardized fold coordinates on a common convex neighborhood of
the complete Gaussian segment.  The units and chart are jointly produced. -/
lemma actual_normalized_gaussian_fold_chart (a : ℝ) (ha : 0 < a) (hay : a < y₀)
    (Ω : Set ℂ) (hΩ : IsOpen Ω) (hcover : ∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ Ω) :
    ∃ F : ActualGaussianUnits (y₀-a), ∃ V : Set ℂ,
      IsOpen V ∧ Convex ℝ V ∧ (∀ Y ∈ Icc a y₀, (Y:ℂ) ∈ V) ∧
      V ⊆ Ω ∧ V ⊆ F.parameterDomain ∧
      ∃ r : ℝ, 0 < r ∧ ∃ q : ℂ × ℂ → ℂ,
        AnalyticOnNhd ℂ q (V ×ˢ Metric.ball 0 r) ∧
        (∀ Y ∈ V, q (Y,0)=1) ∧
        (∀ Y ∈ V, ∀ u ∈ Metric.ball (0:ℂ) r,
          q (Y,u) ≠ 0 ∧ q (Y,u) ∈ Complex.slitPlane ∧
          X ((y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u))=
            X Y*Complex.exp (Complex.I*u*F.inverseVariance Y) ∧
          (y₀:ℂ)-((y₀:ℂ)-Y)*q (Y,u) ∈ Ω ∩ F.parameterDomain) := by
  obtain ⟨F⟩ := exists_actual_gaussian_units (y₀-a) ⟨(sub_pos.mpr hay).le,sub_lt_self _ ha⟩
  let Ω' : Set ℂ := Ω ∩ F.parameterDomain
  have hΩ' : IsOpen Ω' := hΩ.inter F.parameterDomain_open
  have hcover' (Y : ℝ) (hY : Y ∈ Icc a y₀) : (Y:ℂ) ∈ Ω' :=
    ⟨hcover Y hY,F.parameterDomain_cover a Y hY⟩
  obtain ⟨V₀,hV₀,_hconv₀,hcover₀,hV₀Ω,R,hR,q₀,hq₀,haxis₀,hfold₀,hnear₀,hshift₀⟩ :=
    actual_global_gaussian_fold_chart a ha.le Ω' hΩ' hcover'
  let L : ℂ → ℂ := fun Y => F.L ((y₀:ℂ)-Y)
  have hL : AnalyticOnNhd ℂ L F.parameterDomain := by
    intro Y hY
    exact (F.L_analytic _ hY).comp (analyticAt_const.sub analyticAt_id)
  obtain ⟨V,hV,hconv,hcoverV,hVU,r,hr,q,hq,haxis,_hformula,hfold,hnear,hshift⟩ :=
    gaussian_fold_chart_rescale a y₀ F.parameterDomain V₀ Ω' F.parameterDomain_open hV₀
      (F.parameterDomain_cover a) hcover₀ L hL R hR q₀ hq₀ haxis₀ hfold₀ hnear₀ hshift₀
  refine ⟨F,V,hV,hconv,hcoverV,(fun Y hY => (hV₀Ω (hVU hY).2).1),
    (fun Y hY => (hVU hY).1),r,hr,q,hq,haxis,?_⟩
  intro Y hY u hu
  have hn := hnear Y hY u hu
  have hre : 0 < (q (Y,u)).re := by
    have hb := (abs_le.mp (Complex.abs_re_le_norm (q (Y,u)-1))).1
    simp only [Complex.sub_re,Complex.one_re] at hb
    linarith only [hn,hb]
  have hs : q (Y,u) ∈ Complex.slitPlane := Or.inl hre
  exact ⟨Complex.slitPlane_ne_zero hs,hs,hfold Y hY u hu,hshift Y hY u hu⟩

end WP.HigherOrder.V5
