import Papers.WP.Proof.Analysis.Painleve.RotatedNativeResidualIdentity

noncomputable section
namespace WP.Analysis.PainleveRotatedNative
open Complex Filter
open scoped Topology

variable {b : ℂ}

/-- A genuine analytic native solution gives a genuine analytic PI germ by the
actual analytic local inverse of the exact (coordinate b) map. No formal series or
GIKM existence package is used. -/
theorem exists_local_pi_of_native (h : ℂ → ℂ) (x₀ : ℂ) (hx₀ : x₀≠0)
    (hx : (Complex.exp b*x₀)/(action : ℂ)∈Complex.slitPlane) (hh : AnalyticAt ℂ h x₀)
    (hode : ∀ᶠ x in 𝓝 x₀, nativeResidual h x=0) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u ((coordinate b) x₀) ∧
      (∀ᶠ z in 𝓝 ((coordinate b) x₀), piResidual u z=0) ∧
      (nativeTransform b) u =ᶠ[𝓝 x₀] h := by
  have hc := coordinate_analyticAt x₀ hx
  have hc' := coordinate_deriv_ne_zero x₀ hx₀ hx
  let r := hc.hasStrictDerivAt.localInverse _ _ _ hc'
  have hra : AnalyticAt ℂ r ((coordinate b) x₀) := hc.analyticAt_localInverse hc'
  have hr₀ : r ((coordinate b) x₀)=x₀ := HasStrictFDerivAt.localInverse_apply_image ..
  have hleft : ∀ᶠ x in 𝓝 x₀, r ((coordinate b) x)=x := HasStrictDerivAt.eventually_left_inverse ..
  have hright : ∀ᶠ z in 𝓝 ((coordinate b) x₀), (coordinate b) (r z)=z :=
    HasStrictDerivAt.eventually_right_inverse ..
  let u : ℂ → ℂ := fun z => (fifthRoot b) (r z)^2*(h (r z)+1-4/(25*(r z)^2))
  have hu : AnalyticAt ℂ u ((coordinate b) x₀) := by
    change AnalyticAt ℂ ((fun x : ℂ => (fifthRoot b) x^2*(h x+1-4/(25*x^2))) ∘ r) ((coordinate b) x₀)
    apply AnalyticAt.comp _ hra
    rw [hr₀]
    apply AnalyticAt.mul ((fifthRoot_analyticAt x₀ hx).pow 2)
    apply AnalyticAt.sub (hh.add analyticAt_const)
    exact analyticAt_const.div (analyticAt_const.mul (analyticAt_id.pow 2))
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₀))
  have htransform : (nativeTransform b) u =ᶠ[𝓝 x₀] h := by
    filter_upwards [hleft] with x hxinv
    dsimp only [nativeTransform,u]
    rw [hxinv]
    field_simp [fifthRoot_ne_zero x]
    ring
  have hslit : ∀ᶠ x in 𝓝 x₀, (Complex.exp b*x)/(action : ℂ)∈Complex.slitPlane :=
    (show Continuous (fun x : ℂ => (Complex.exp b*x)/(action : ℂ)) by fun_prop).continuousAt.eventually
      (Complex.isOpen_slitPlane.mem_nhds hx)
  have hualong : ∀ᶠ x in 𝓝 x₀, AnalyticAt ℂ u ((coordinate b) x) :=
    hc.continuousAt.tendsto.eventually hu.eventually_analyticAt
  have hpiAlong : ∀ᶠ x in 𝓝 x₀, piResidual u ((coordinate b) x)=0 := by
    filter_upwards [hslit,eventually_ne_nhds hx₀,hualong,htransform.eventually_nhds,hode]
      with x hxs hx0 hux hheq hzero
    apply (nativeTransform_residual_zero_iff u x hx0 hxs hux).mp
    rw [nativeResidual_congr hheq]
    exact hzero
  have hrt : Tendsto r (𝓝 ((coordinate b) x₀)) (𝓝 x₀) := by
    simpa only [hr₀] using hra.continuousAt.tendsto
  refine ⟨u,hu,?_,htransform⟩
  filter_upwards [hrt.eventually hpiAlong,hright] with z hz hrz
  rwa [hrz] at hz

end WP.Analysis.PainleveRotatedNative
