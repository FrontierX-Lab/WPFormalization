import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceSectorAngles
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceUniformConeDecay

noncomputable section
namespace WP.Analysis.PainleveBorel
open WP.External.PainleveAnalytic

/-- The exact right-sector decay clause for the actual glued Laplace function.
It is proved uniformly in every closed right-sector angle, using one ray. -/
theorem gluedNativeLaplace_right_decay {σ : ℝ} (hσ : |σ|=1) :
    ∀ ε : ℝ, 0<ε → ε<Real.pi/2 → ∃ C R : ℝ, 0<C ∧ 0<R ∧
      ∀ t φ : ℝ, R≤t → |φ|≤Real.pi/2-ε →
        ‖gluedNativeLaplace σ (ray φ t)‖≤C*Real.rpow t (-4) := by
  intro ε hε hεpi
  have hδ : 0<ε/2 := half_pos hε
  have hδpi : ε/2<Real.pi := by linarith [Real.pi_pos]
  let u : SignedLaplaceRay σ := ⟨Complex.exp (Complex.I*((σ*(ε/2):ℝ):ℂ)),
    complexPhase_norm _, signed_small_phase_positive hσ hδ hδpi⟩
  have hc : 0<Real.sin (ε/2) := Real.sin_pos_of_pos_of_lt_pi hδ hδpi
  obtain ⟨C,R,hC,hR,hb⟩ := nativeLaplace_uniform_cone_decay u.property.1
    (signedLaplaceRay_im_ne_zero u) hc
  refine ⟨C,R,hC,hR,?_⟩
  intro t φ ht hφ
  have htre : Real.sin (ε/2)*t≤(ray φ t*u.val).re := by
    simpa only [mul_comm, u] using ray_small_phase_product_re_lower hσ hε hφ (hR.le.trans ht)
  obtain ⟨hd,he⟩ := hb t ht (ray φ t) htre
  rw [gluedNativeLaplace_eq_on_ray hσ u hd]
  exact he

end WP.Analysis.PainleveBorel
