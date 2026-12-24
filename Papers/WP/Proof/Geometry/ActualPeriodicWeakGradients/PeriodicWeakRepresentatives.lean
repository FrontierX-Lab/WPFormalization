import Papers.WP.Proof.Geometry.ActualPeriodicWeakGradients.WeakAngularTranslation

/-! Exact periodic derivative representatives are constructed by the genuine
fractional angular coordinate. Their equality to the original derivatives
holds a.e. on the full infinite strip, not merely on one cell. -/

noncomputable section

open Set MeasureTheory Filter

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

def cylinderWeakPeriodization (g : Plane → ℂ) (p : Plane) : ℂ := g (p.1, Int.fract p.2)

theorem cylinderWeakPeriodization_periodic (g : Plane → ℂ) :
    cylinderPeriodic (cylinderWeakPeriodization g) := by
  intro r theta
  simp only [cylinderWeakPeriodization, Int.fract_add_one]

theorem cylinder_periodization_ae_of_integer_covariance (lo hi : ℝ) (g : Plane → ℂ)
    (hg : ∀ n : ℤ, (g ∘ cylinderAngularShift (n : ℝ)) =ᵐ[volume.restrict (openCylinder lo hi)] g) :
    cylinderWeakPeriodization g =ᵐ[volume.restrict (openCylinder lo hi)] g := by
  have ha : ∀ᵐ p ∂volume.restrict (openCylinder lo hi),
      ∀ n : ℤ, (g ∘ cylinderAngularShift (n : ℝ)) p = g p := ae_all_iff.mpr hg
  filter_upwards [ha] with p hp
  rcases p with ⟨r, theta⟩
  have hn := hp (-Int.floor theta)
  simpa only [Function.comp_apply, cylinderAngularShift, Prod.mk_add_mk, add_zero,
    cylinderWeakPeriodization, Int.fract, Int.cast_neg, sub_eq_add_neg] using hn

theorem periodic_weak_gradient_periodization_ae (lo hi : ℝ) (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder lo hi) u gx gy) (hp : cylinderPeriodic u) :
    cylinderWeakPeriodization gx =ᵐ[volume.restrict (openCylinder lo hi)] gx ∧
    cylinderWeakPeriodization gy =ᵐ[volume.restrict (openCylinder lo hi)] gy :=
  ⟨cylinder_periodization_ae_of_integer_covariance lo hi gx
    (fun n => (periodic_weak_gradient_integer_covariance lo hi u gx gy hw hp n).1),
    cylinder_periodization_ae_of_integer_covariance lo hi gy
      (fun n => (periodic_weak_gradient_integer_covariance lo hi u gx gy hw hp n).2)⟩

theorem cylinder_strip_ae_on_cell {lo hi : ℝ} {f g : Plane → ℂ}
    (h : f =ᵐ[volume.restrict (openCylinder lo hi)] g) :
    f =ᵐ[cylinderMeasure lo hi] g := by
  apply h.filter_mono
  apply ae_mono
  exact Measure.restrict_mono (fun p hp => hp.1) le_rfl

theorem periodic_weak_H1_representatives (lo hi : ℝ) (u gx gy : Plane → ℂ)
    (hw : WeakGradientOn (openCylinder lo hi) u gx gy) (hp : cylinderPeriodic u)
    (hx : MemLp gx 2 (cylinderMeasure lo hi)) (hy : MemLp gy 2 (cylinderMeasure lo hi)) :
    WeakGradientOn (openCylinder lo hi) u (cylinderWeakPeriodization gx)
      (cylinderWeakPeriodization gy) ∧
    cylinderPeriodic (cylinderWeakPeriodization gx) ∧
    cylinderPeriodic (cylinderWeakPeriodization gy) ∧
    (cylinderWeakPeriodization gx =ᵐ[volume.restrict (openCylinder lo hi)] gx) ∧
    (cylinderWeakPeriodization gy =ᵐ[volume.restrict (openCylinder lo hi)] gy) ∧
    MemLp (cylinderWeakPeriodization gx) 2 (cylinderMeasure lo hi) ∧
    MemLp (cylinderWeakPeriodization gy) 2 (cylinderMeasure lo hi) := by
  obtain ⟨hax, hay⟩ := periodic_weak_gradient_periodization_ae lo hi u gx gy hw hp
  refine ⟨weakGradientOn_congr_gradient_ae hw hax.symm hay.symm,
    cylinderWeakPeriodization_periodic gx, cylinderWeakPeriodization_periodic gy,
    hax, hay, ?_, ?_⟩
  · exact (memLp_congr_ae (cylinder_strip_ae_on_cell hax)).mpr hx
  · exact (memLp_congr_ae (cylinder_strip_ae_on_cell hay)).mpr hy

end WP.V5.Stage1.FermiCollar
