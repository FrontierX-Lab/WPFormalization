import Papers.WP.Proof.Geometry.ActualSimpleCollarEmbedding
import Papers.WP.Proof.Geometry.ActualSurfaceDirichlet.SimpleCollarEnergy
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Metric _root_.Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicCollar WP.External.ShortLoopStraighteningGeometry
open WP.V5.Stage1.FermiCollar

private theorem continuous_log_cosh : Continuous (fun r : ℝ => Real.log (Real.cosh r)) :=
  Real.continuous_cosh.log (fun r => (Real.cosh_pos r).ne')

/-- Translate the logarithmic height coordinate into the physical longitudinal
coordinate at each actual Fermi radius. -/
private def fermiCyclicCoordinates (ell : ℝ) : ℝ × AddCircle ell ≃ₜ ℝ × AddCircle ell where
  toFun p := (Real.sinh p.1, p.2 - ((Real.log (Real.cosh p.1) : ℝ) : AddCircle ell))
  invFun p := (Real.arsinh p.1, p.2 + ((Real.log (Real.cosh (Real.arsinh p.1)) : ℝ) : AddCircle ell))
  left_inv p := by simp only [Real.arsinh_sinh, sub_add_cancel]
  right_inv p := by simp only [Real.sinh_arsinh, add_sub_cancel_right]
  continuous_toFun := (Real.continuous_sinh.comp continuous_fst).prodMk
    (continuous_snd.sub ((AddCircle.continuous_mk' ell).comp
      (continuous_log_cosh.comp continuous_fst)))
  continuous_invFun := (Real.continuous_arsinh.comp continuous_fst).prodMk
    (continuous_snd.add ((AddCircle.continuous_mk' ell).comp
      (continuous_log_cosh.comp (Real.continuous_arsinh.comp continuous_fst))))

private def fermiCyclicChart (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) :
    ℝ × AddCircle (translationLength A) ≃ₜ OrbitSurface (Subgroup.zpowers A) :=
  (fermiCyclicCoordinates (translationLength A)).trans (quotientHomeomorph A hA).symm

private theorem fermiCyclicChart_apply (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|) (r s : ℝ) :
    fermiCyclicChart A hA (r, (s : AddCircle (translationLength A))) =
      OrbitSurface.projection (Subgroup.zpowers A) (conjugator A hA • fermiPoint r s) := by
  apply (quotientHomeomorph A hA).injective
  rw [quotientHomeomorph_projection]
  simp only [fermiCyclicChart, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hangle : translationLength A * (s / translationLength A) = s :=
    mul_div_cancel₀ s (translationLength_pos A hA).ne'
  have hc := cyclic_coordinates_conjugated_fermi A hA (translationLength A) r
    (s / translationLength A)
  rw [hangle] at hc
  let p := coordinates A hA (conjugator A hA • fermiPoint r s)
  change (Real.sinh r, (s : AddCircle (translationLength A)) -
    (Real.log (Real.cosh r) : AddCircle (translationLength A))) =
      (p.1, (p.2 : AddCircle (translationLength A)))
  simp only [p, hc, AddCircle.coe_sub]

/-- The signed radial coordinate and the physical angle modulo its actual
translation length map into the original orbit surface. -/
def actualFermiCylinder (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) :
    C(ℝ × AddCircle (translationLength (γ : SL(2, ℝ))), OrbitSurface Γ) :=
  let e := fermiCyclicChart γ hγ
  (cyclicInclusion Γ γ).comp ⟨e, e.continuous⟩

@[simp] theorem actualFermiCylinder_apply (Γ : Subgroup SL(2, ℝ)) (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|) (r s : ℝ) :
    actualFermiCylinder Γ γ hγ (r, (s : AddCircle (translationLength (γ : SL(2, ℝ))))) =
      OrbitSurface.projection Γ (conjugator γ hγ • fermiPoint r s) := by
  change cyclicInclusion Γ γ (fermiCyclicChart γ hγ (r, _)) = _
  rw [fermiCyclicChart_apply, cyclicInclusion_projection]

/-- The actual collar cylinder embeds on every open radial subband of the
simple-loop collar. -/
theorem actualFermiCylinder_isOpenEmbedding (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (f : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple)
    (F : C(unitInterval, ℍ)) (hF : ∀ t, OrbitSurface.projection Γ (F t) = f.map t)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (ρ : ℝ) (hρ : ρ ≤ Real.arsinh (1 / Real.sinh (translationLength (γ : SL(2, ℝ)) / 2))) :
    IsOpenEmbedding (fun p : {p : ℝ × AddCircle (translationLength (γ : SL(2, ℝ))) |
      |p.1| < ρ} => actualFermiCylinder Γ γ hγ p.val) := by
  let ell := translationLength (γ : SL(2, ℝ))
  let band : Set (ℝ × AddCircle ell) := {p | |p.1| < ρ}
  change IsOpenEmbedding (fun p : band => actualFermiCylinder Γ γ hγ p.val)
  have hOpen : IsOpen band := isOpen_lt continuous_fst.abs continuous_const
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap
  · exact (actualFermiCylinder Γ γ hγ).continuous.comp continuous_subtype_val
  · rintro ⟨⟨r, a⟩, hr⟩ ⟨⟨u, b⟩, hu⟩ h
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    change actualFermiCylinder Γ γ hγ (r, (s : AddCircle ell)) =
      actualFermiCylinder Γ γ hγ (u, (v : AddCircle ell)) at h
    rw [actualFermiCylinder_apply, actualFermiCylinder_apply] at h
    obtain ⟨g, hg⟩ := (OrbitSurface.projection_eq_iff Γ _ _).mp h
    change (g : SL(2, ℝ)) • (conjugator γ hγ • fermiPoint r s) =
      conjugator γ hγ • fermiPoint u v at hg
    have hel : ell ≠ 0 := (translationLength_pos γ hγ).ne'
    have ht (r s : ℝ) : infDist (conjugator γ hγ • fermiPoint r s)
        (range (hyperbolicAxis γ hγ)) = |r| := by
      have h := conjugated_fermi_axis_distance γ hγ ell r (s / ell)
      rw [mul_div_cancel₀ s hel] at h
      exact h
    have hr' := (show |r| < ρ from hr).trans_le hρ
    have hu' := (show |u| < ρ from hu).trans_le hρ
    obtain ⟨j, hj⟩ := simple_lift_collar_identification_is_power Γ f hf F hF γ hEnd hγ
      g (conjugator γ hγ • fermiPoint r s) (by rwa [ht]) (by rwa [hg, ht])
    rw [hj] at hg
    change ((γ : SL(2, ℝ)) ^ j) • (conjugator γ hγ • fermiPoint r s) =
      conjugator γ hγ • fermiPoint u v at hg
    apply Subtype.ext
    apply (fermiCyclicChart γ hγ).injective
    rw [fermiCyclicChart_apply, fermiCyclicChart_apply]
    exact (OrbitSurface.projection_eq_iff _ _ _).mpr
      ⟨⟨(γ : SL(2, ℝ)) ^ j, Subgroup.zpow_mem_zpowers _ j⟩, hg⟩
  · exact ((cyclicInclusion_isOpenMap Γ γ).comp (fermiCyclicChart γ hγ).isOpenMap).comp
      hOpen.isOpenMap_subtype_val

end WP.Spectral.RelativeGeodesic
