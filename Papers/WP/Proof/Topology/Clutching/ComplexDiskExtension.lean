import Papers.WP.Proof.Topology.Clutching.CircleDiskExtension

noncomputable section
namespace WP.CircleLift
open Set Topology

def boundaryLogNorm (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) : C(Circle,ℝ) :=
  ⟨fun z => Real.log ‖f z‖,f.continuous.norm.log (fun z => norm_ne_zero_iff.mpr (hf z))⟩

/-- A genuine continuous nowhere-zero complex extension of the original boundary scalar.
The actual argument and log norm are extended, so the extension cannot acquire zeros. -/
theorem exists_nonzero_complex_disk_extension (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0)
    (h : winding (normalizedLoop (phaseMap f hf))=0) :
    ∃ F : C(ClosedDisk,ℂ),(∀ z,F z≠0) ∧ ∀ z,F (boundaryPoint z)=f z := by
  obtain ⟨G,hG⟩ := exists_circle_disk_extension (phaseMap f hf) h
  obtain ⟨L,hL⟩ := exists_real_disk_extension (boundaryLogNorm f hf)
  let F : C(ClosedDisk,ℂ) :=
    ⟨fun z => (Real.exp (L z) : ℂ)*(G z : ℂ),
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp L.continuous)).mul
        (continuous_subtype_val.comp G.continuous)⟩
  refine ⟨F,?_,?_⟩
  · intro z
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)) (G z).coe_ne_zero
  · intro z
    change (Real.exp (L (boundaryPoint z)) : ℂ)*(G (boundaryPoint z) : ℂ) = f z
    rw [hL,hG]
    change (Real.exp (Real.log ‖f z‖) : ℂ)*(f z/(‖f z‖ : ℂ)) = f z
    rw [Real.exp_log (norm_pos_iff.mpr (hf z))]
    have hn : (‖f z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hf z))
    field_simp

/-- Exact extension criterion for actual continuous nonzero complex disk gauges. -/
theorem nonzero_complex_disk_extension_iff_winding_zero (f : C(Circle,ℂ)) (hf : ∀ z,f z≠0) :
    (∃ F : C(ClosedDisk,ℂ),(∀ z,F z≠0) ∧ ∀ z,F (boundaryPoint z)=f z) ↔
      winding (normalizedLoop (phaseMap f hf))=0 := by
  constructor
  · rintro ⟨F,hF,hb⟩
    have he : phaseMap f hf = boundaryMap (phaseMap F hF) := by
      apply DFunLike.ext
      intro z
      apply Circle.ext
      change f z/(‖f z‖ : ℂ)=F (boundaryPoint z)/(‖F (boundaryPoint z)‖ : ℂ)
      rw [hb]
    rw [he]
    exact boundary_winding_zero (phaseMap F hF)
  · exact exists_nonzero_complex_disk_extension f hf

end WP.CircleLift
