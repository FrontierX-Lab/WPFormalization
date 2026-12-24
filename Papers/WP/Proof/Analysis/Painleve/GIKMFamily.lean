import Papers.WP.Proof.Analysis.Painleve.GIKMRotatedODE

noncomputable section
namespace WP.Analysis.PainleveGIKMActual
open Set Complex
open WP.External.PainleveAnalytic

/-- The actual five-fold family generated from the wide-sector Borel-Laplace
solution and its genuine global PI continuation. -/
noncomputable def family (k : ℤ) (z : ℂ) : ℂ :=
  rotationFactor k^2*baseSolution (rotationFactor k*z)

lemma family_zero : family 0=baseSolution := by
  funext z
  simp [family,rotationFactor]

theorem family_periodic (k : ℤ) (z : ℂ) : family (k+5) z=family k z := by
  simp only [family,rotationFactor_periodic]

/-- Exactly the original GIKM rotation field, on the same actual family. -/
theorem family_rotation (k : ℤ) (z : ℂ) :
    family k z=Complex.exp (-Complex.I*((8*Real.pi*k/5:ℝ):ℂ))*
      family 0 (Complex.exp (-Complex.I*((4*Real.pi*k/5:ℝ):ℂ))*z) := by
  rw [family_zero]
  unfold family
  rw [rotationFactor_square]
  rfl

/-- Exactly the original whole-plane analytic-locus PI equation for every
integer index. No sector premise or unrelated extension is introduced. -/
theorem family_ode (k : ℤ) (z : ℂ) (hz : AnalyticAt ℂ (family k) z) :
    deriv (deriv (family k)) z=6*(family k z)^2-6*z :=
  pi_rotated_ode baseSolution baseSolution_ode (rotationFactor k) (rotationFactor_fifth k) z hz

/-- Exactly the original full-width GIKM analytic sector field, including all
integer rotations and every allowed angular margin. -/
theorem family_sector_analytic (k : ℤ) (ε : ℝ) (hε : 0<ε) (hεpi : ε<4*Real.pi/5) :
    ∃R : ℝ,0<R ∧ AnalyticOnNhd ℂ (family k) (gikmSector k ε R) := by
  obtain ⟨R,hR,hbase⟩ := baseSolution_sector_analytic ε hε hεpi
  refine ⟨R,hR,?_⟩
  rintro z ⟨t,φ,ht,hlo,hhi,rfl⟩
  have hm : ray (φ-4*Real.pi*k/5) t∈gikmSector 0 ε R := by
    refine ⟨t,φ-4*Real.pi*k/5,ht,?_,?_,rfl⟩
    · norm_num
      linarith
    · norm_num
      linarith
  have ha := hbase _ hm
  rw [←rotationFactor_mul_ray] at ha
  exact analyticAt_const.mul (ha.comp (analyticAt_const.mul analyticAt_id))

end WP.Analysis.PainleveGIKMActual
