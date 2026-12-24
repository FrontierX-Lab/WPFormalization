import Papers.WP.Proof.Local.NonannularVariance.Criterion

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter
open scoped Topology ENNReal
universe u
namespace WP.V5.Stage1.NonannularVariance

theorem scaled_nn_second_moment_upper
    (Z p : ℕ→ℝ≥0∞) (q e : ℕ→ℝ) (A Q : ℝ)
    (hq : Tendsto q atTop (𝓝 Q)) (he : Tendsto e atTop (𝓝 (0 : ℝ)))
    (hdom : ∀ᶠm in atTop,Z m≤ENNReal.ofReal ((q m)^2)*p m+ENNReal.ofReal (e m))
    (hp : ∀eps : ℝ,0<eps→∀ᶠm in atTop,p m≤ENNReal.ofReal (A^2)+ENNReal.ofReal eps) :
    ∀eps : ℝ,0<eps→∀ᶠm in atTop,Z m≤ENNReal.ofReal ((Q*A)^2+eps):=by
  intro eps heps
  let D:=Q^2+1
  have hD : 0<D:=by dsimp only [D];positivity
  have hdelta : 0<eps/(3*D):=div_pos heps (by positivity)
  have hqbound : ∀ᶠm in atTop,(q m)^2≤D:=
    (hq.pow 2).eventually_le_const (by dsimp only [D];linarith)
  have hdiff:=(Metric.tendsto_nhds.mp ((hq.pow 2).mul_const (A^2))) (eps/3) (by positivity)
  have hebound:=he.eventually_le_const (show (0 : ℝ)<eps/3 by positivity)
  filter_upwards [hdom,hp (eps/(3*D)) hdelta,hqbound,hdiff,hebound] with m hZ hpM hqM hdM heM
  have hmul : (q m)^2*(eps/(3*D))≤eps/3:=by
    calc
      _≤D*(eps/(3*D)):=mul_le_mul_of_nonneg_right hqM hdelta.le
      _=eps/3:=by field_simp
  have hreal : (q m)^2*(A^2+eps/(3*D))+eps/3≤(Q*A)^2+eps:=by
    rw [Real.dist_eq,abs_lt] at hdM
    nlinarith
  calc
    Z m≤ENNReal.ofReal ((q m)^2)*(ENNReal.ofReal (A^2)+ENNReal.ofReal (eps/(3*D)))+
        ENNReal.ofReal (eps/3):=
      hZ.trans (add_le_add (mul_le_mul' le_rfl hpM) (ENNReal.ofReal_le_ofReal heM))
    _=ENNReal.ofReal ((q m)^2*(A^2+eps/(3*D))+eps/3):=by
      rw [←ENNReal.ofReal_add (sq_nonneg A) hdelta.le,
        ←ENNReal.ofReal_mul (sq_nonneg (q m)),
        ←ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (by positivity)) (by positivity)]
    _≤_:=ENNReal.ofReal_le_ofReal hreal

theorem centered_square_tendsto_zero_of_nn_second_moment
    {X : ℕ→Type u} [∀m,MeasurableSpace (X m)]
    (mu : ∀m,Measure (X m)) [∀m,IsProbabilityMeasure (mu m)]
    (v : ∀m,X m→ℝ) (ell : ℝ)
    (hMem : ∀ᶠm in atTop,MemLp (v m) 2 (mu m))
    (hmean : Tendsto (fun m=>∫x,v m x ∂mu m) atTop (𝓝 ell))
    (hsecond : ∀eps : ℝ,0<eps→∀ᶠm in atTop,
      (∫⁻x,ENNReal.ofReal ((v m x)^2) ∂mu m)≤ENNReal.ofReal (ell^2+eps)) :
    Tendsto (fun m=>∫x,(v m x-∫y,v m y ∂mu m)^2 ∂mu m) atTop (𝓝 (0 : ℝ)):=by
  apply centered_square_tendsto_zero_of_second_moment mu v ell hMem hmean
  intro eps heps
  filter_upwards [hMem,hsecond eps heps] with m hm hupper
  have heq:=ofReal_integral_eq_lintegral_ofReal hm.integrable_sq
    (Filter.Eventually.of_forall (fun x=>sq_nonneg (v m x)))
  rw [←heq] at hupper
  have hr:=ENNReal.toReal_mono ENNReal.ofReal_ne_top hupper
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (fun x=>sq_nonneg (v m x))),
    ENNReal.toReal_ofReal (show 0≤ell^2+eps by positivity)] using hr

end WP.V5.Stage1.NonannularVariance
