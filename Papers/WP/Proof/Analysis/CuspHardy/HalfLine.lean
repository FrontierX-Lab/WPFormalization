import Papers.WP.Proof.Analysis.CuspHardy.Finite

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.CuspHardy
open Set MeasureTheory Filter
open scoped _root_.Topology

lemma massDensity_nonneg (b:ℝ)(f:ℝ→ℝ)(u:ℝ) : 0 ≤ massDensity b f u:=by
  unfold massDensity
  positivity

lemma massDensity_continuousOn (b:ℝ)(hb:0 < b)(f:ℝ→ℝ)
    (hf:ContinuousOn f (Ici (0:ℝ))) : ContinuousOn (massDensity b f) (Ici (0:ℝ)):=by
  apply (continuousOn_const.mul (hf.pow 2)).div (by fun_prop)
  intro u hu
  have hp:0 ≤ b*u:=mul_nonneg hb.le hu
  have hd:1+b*u≠0:=by linarith
  exact pow_ne_zero _ hd

private theorem halfline_cusp_hardy_sharp_of_finite (b : ℝ) (f fp : ℝ → ℝ)
    (hEnergy : IntegrableOn (fun u => (fp u)^2) (Ioi (0 : ℝ)))
    (hLocal : ∀ j : ℕ, IntervalIntegrable (massDensity b f) volume 0 (j : ℝ))
    (hFinite : ∀ j : ℕ, (∫ u in (0 : ℝ)..(j : ℝ), massDensity b f u) ≤
      2*b*(f 0)^2+4*(∫ u in (0 : ℝ)..(j : ℝ), (fp u)^2)) :
    IntegrableOn (massDensity b f) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), massDensity b f u) ≤
        2*b*(f 0)^2+4*(∫ u in Ioi (0 : ℝ), (fp u)^2) := by
  have hprefix:∀j:ℕ,(∫u in (0:ℝ)..(j:ℝ),massDensity b f u) ≤
      2*b*(f 0)^2+4*(∫u in Ioi (0:ℝ),(fp u)^2):=by
    intro j
    have h := hFinite j
    have he:(∫u in (0:ℝ)..(j:ℝ),(fp u)^2) ≤ ∫u in Ioi (0:ℝ),(fp u)^2:=by
      rw [intervalIntegral.integral_of_le (Nat.cast_nonneg j)]
      exact integral_mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
        (Eventually.of_forall (fun u=>sq_nonneg (fp u))) hEnergy
    linarith
  have hi:IntegrableOn (massDensity b f) (Ioi (0:ℝ)):=by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded
      (2*b*(f 0)^2+4*(∫u in Ioi (0:ℝ),(fp u)^2)) 0
      (fun j:ℕ=>(hLocal j).1) tendsto_natCast_atTop_atTop
    filter_upwards with j
    simpa only [Real.norm_eq_abs,abs_of_nonneg (massDensity_nonneg b f _)] using hprefix j
  refine ⟨hi,?_⟩
  have hmLim:=intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop:Tendsto (fun j:ℕ=>(j:ℝ)) atTop atTop)
  exact le_of_tendsto hmLim (Eventually.of_forall hprefix)

/-- The genuine unbounded cusp inequality. Finite radial energy internally
proves weighted L2 integrability; no compact radial support or vanishing
boundary condition at infinity is imposed. -/
theorem halfline_cusp_hardy_sharp (b:ℝ)(hb:0 < b)(f fp:ℝ→ℝ)
    (hf:∀u:ℝ,0 ≤ u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (0:ℝ)))
    (hEnergy:IntegrableOn (fun u:ℝ=>(fp u)^2) (Ioi (0:ℝ))) :
    IntegrableOn (massDensity b f) (Ioi (0:ℝ)) ∧
    (∫u in Ioi (0:ℝ),massDensity b f u) ≤
      2*b*(f 0)^2+4*(∫u in Ioi (0:ℝ),(fp u)^2) := by
  have hfc:ContinuousOn f (Ici (0:ℝ)):=
    fun u hu=>(hf u hu).continuousAt.continuousWithinAt
  have hmass:=massDensity_continuousOn b hb f hfc
  have hloc:∀j:ℕ,IntervalIntegrable (massDensity b f) volume 0 (j:ℝ):=by
    intro j
    exact (hmass.mono (fun _ h=>h.1)).intervalIntegrable_of_Icc (Nat.cast_nonneg j)
  exact halfline_cusp_hardy_sharp_of_finite b f fp hEnergy hloc
    (fun j => finite_cusp_hardy_sharp b j hb (Nat.cast_nonneg j) f fp
      (fun u hu => hf u hu.1) (hfp.mono (fun _ hu => hu.1)))

/-- The same radial Hardy inequality for every locally absolutely continuous
weak representative with finite half-line radial energy. -/
theorem halfline_cusp_hardy_of_absolutelyContinuous (b : ℝ) (hb : 0 < b) (f : ℝ → ℝ)
    (hf : ∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval f 0 R)
    (hEnergy : IntegrableOn (fun u => (deriv f u)^2) (Ioi (0 : ℝ))) :
    IntegrableOn (massDensity b f) (Ioi (0 : ℝ)) ∧
      (∫ u in Ioi (0 : ℝ), massDensity b f u) ≤
        2*b*(f 0)^2+8*(∫ u in Ioi (0 : ℝ), (deriv f u)^2) := by
  have hR (j : ℕ) : IntervalIntegrable (fun u => (deriv f u)^2) volume 0 (j : ℝ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg j)]
    exact hEnergy.mono_set Ioc_subset_Ioi_self
  have hFinite (j : ℕ) := finite_cusp_hardy_sharp_of_absolutelyContinuous b j hb
    (Nat.cast_nonneg j) f (hf j (Nat.cast_nonneg j)) (hR j)
  obtain ⟨hi,h⟩ := halfline_cusp_hardy_sharp_of_finite b f (deriv f) hEnergy
    (fun j => (hFinite j).1) (fun j => (hFinite j).2)
  have hE : 0 ≤ ∫ u in Ioi (0 : ℝ), (deriv f u)^2 := integral_nonneg (fun _ => sq_nonneg _)
  exact ⟨hi, by linarith⟩

/-- Exact constants and absolute-value normalization printed in the source. -/
theorem halfline_cusp_hardy (b:ℝ)(hb:0 < b)(f fp:ℝ→ℝ)
    (hf:∀u:ℝ,0 ≤ u→HasDerivAt f (fp u) u)
    (hfp:ContinuousOn fp (Ici (0:ℝ)))
    (hEnergy:IntegrableOn (fun u:ℝ=>|fp u|^2) (Ioi (0:ℝ))) :
    IntegrableOn (fun u:ℝ=>b^2*|f u|^2/(1+b*u)^2) (Ioi (0:ℝ)) ∧
    (∫u in Ioi (0:ℝ),b^2*|f u|^2/(1+b*u)^2) ≤
      2*b*|f 0|^2+8*(∫u in Ioi (0:ℝ),|fp u|^2) := by
  have he:IntegrableOn (fun u:ℝ=>(fp u)^2) (Ioi (0:ℝ)):=by simpa only [sq_abs] using hEnergy
  obtain ⟨hi,h⟩:=halfline_cusp_hardy_sharp b hb f fp hf hfp he
  have hpos:0 ≤ ∫u in Ioi (0:ℝ),(fp u)^2:=integral_nonneg (fun _=>sq_nonneg _)
  change (∫u in Ioi (0:ℝ),b^2*(f u)^2/(1+b*u)^2) ≤ _ at h
  change IntegrableOn (fun u:ℝ=>b^2*(f u)^2/(1+b*u)^2) (Ioi (0:ℝ)) at hi
  constructor
  · simpa only [sq_abs] using hi
  · simpa only [sq_abs] using (show (∫u in Ioi (0:ℝ),b^2*(f u)^2/(1+b*u)^2) ≤
      2*b*(f 0)^2+8*(∫u in Ioi (0:ℝ),(fp u)^2) by linarith)

end WP.V5.Spectral.CuspHardy
