import Papers.WP.Proof.Geometry.ActualRelativeCollar.AreaDensity
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicNormalTube

/-! On an embedded geodesic Fermi tube the relaxed perimeter controls the
length of its waist segment when the two sides have opposite labels. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set MeasureTheory WP.Geometry.HyperbolicModel WP.Analysis.RelaxedCheeger
open WP.V5.Stage1.FermiCollar WP.V5.Spectral.CollarInflation WP.V5.Spectral.RelativeCollar
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal

/-- The normal lines of the genuine Fermi chart have unit hyperbolic speed. -/
theorem fermiPoint_isometry_normal (s : ℝ) : Isometry (fun r => fermiPoint r s) := by
  apply Isometry.of_dist_eq
  intro a b
  rw [Real.dist_eq]
  apply Real.cosh_injOn (Set.mem_Ici.mpr dist_nonneg) (Set.mem_Ici.mpr (abs_nonneg _))
  rw [Real.cosh_abs, Real.cosh_sub, UpperHalfPlane.cosh_dist']
  change ((Real.exp s * Real.sinh a / Real.cosh a -
    Real.exp s * Real.sinh b / Real.cosh b) ^ 2 +
    (Real.exp s / Real.cosh a) ^ 2 + (Real.exp s / Real.cosh b) ^ 2) /
    (2 * (Real.exp s / Real.cosh a) * (Real.exp s / Real.cosh b)) =
    Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b
  field_simp [Real.exp_ne_zero s, (Real.cosh_pos a).ne', (Real.cosh_pos b).ne']
  linear_combination
    -(Real.cosh b ^ 2) * Real.cosh_sq_sub_sinh_sq a -
    Real.cosh a ^ 2 * Real.cosh_sq_sub_sinh_sq b

/-- Projection to the actual orbit surface preserves the unit Lipschitz bound. -/
theorem actual_fermi_normal_lipschitz
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) (ell t : ℝ) : LipschitzWith 1 (fun r => actualFermiMap Γ A ell (r, t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  calc
    _ ≤ dist (A • fermiPoint a (ell * t)) (A • fermiPoint b (ell * t)) :=
      OrbitSurface.dist_projection_le Γ _ _
    _ = dist (fermiPoint a (ell * t)) (fermiPoint b (ell * t)) := dist_smul _ _ _
    _ = _ := by rw [(fermiPoint_isometry_normal (ell * t)).dist_eq, NNReal.coe_one, one_mul]

/-- The contribution of an embedded Fermi tube to the relative relaxed
perimeter is at least the waist length across its angle interval. -/
theorem fermi_waist_length_le_relaxed_perimeter
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (A : SL(2, ℝ)) {ell : ℝ} (hell : 0 < ell) {a b t₀ t₁ : ℝ}
    (ha : a < 0) (hb : 0 < b)
    (hinj : InjOn (actualFermiMap Γ A ell) (Ioc a b ×ˢ Ioc t₀ t₁))
    {D : Set (OrbitSurface Γ)} (hD : MeasurableSet D) (hfin : OrbitSurface.area Γ D ≠ ⊤)
    (hleft : ∀ t ∈ Ioc t₀ t₁, ∀ r ∈ Ioo a 0, actualFermiMap Γ A ell (r, t) ∉ D)
    (hright : ∀ t ∈ Ioc t₀ t₁, ∀ r ∈ Ioo 0 b, actualFermiMap Γ A ell (r, t) ∈ D) :
    ENNReal.ofReal (ell * (t₁ - t₀)) ≤ perimeter (OrbitSurface.area Γ) D hD hfin := by
  let S := Ioc a b ×ˢ Ioc t₀ t₁
  let Ψ := actualFermiMap Γ A ell
  let ν := volume.restrict (Ioc t₀ t₁)
  have hν : ν univ = ENNReal.ofReal (t₁ - t₀) := by
    exact (Measure.restrict_apply_univ _).trans Real.volume_Ioc
  let : IsFiniteMeasure ν := ⟨by rw [hν]; exact ENNReal.ofReal_lt_top⟩
  have hΨ : Measurable Ψ := (actual_fermi_map_continuous Γ A ell).measurable
  have hscale : ENNReal.ofReal ell • (volume : Measure (ℝ × ℝ)) ≤ physicalFermiArea ell := by
    rw [← withDensity_const]
    refine withDensity_mono (ae_of_all _ fun p => ENNReal.ofReal_le_ofReal ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.one_le_cosh p.1) hell.le
  have hprod : (volume.restrict (Ioc a b)).prod ν = volume.restrict S := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  have hmap := Measure.map_mono (Measure.restrict_mono (Subset.rfl (s := S)) hscale) hΨ
  rw [Measure.restrict_smul, Measure.map_smul _ hΨ.aemeasurable,
    actual_fermi_piece_map_eq Γ A ell hell S
      (measurableSet_Ioc.prod measurableSet_Ioc) hinj] at hmap
  have harea : ENNReal.ofReal ell • ((volume.restrict (Ioc a b)).prod ν).map Ψ ≤
      OrbitSurface.area Γ := by
    rw [hprod]
    exact hmap.trans Measure.restrict_le_self
  have h := normal_tube_transverse_mass_le_perimeter (OrbitSurface.area Γ) ν hD hfin hΨ ha hb
    harea (ae_of_all _ (actual_fermi_normal_lipschitz Γ A ell))
    ((ae_restrict_mem measurableSet_Ioc).mono hleft)
    ((ae_restrict_mem measurableSet_Ioc).mono hright)
  simpa only [hν, ENNReal.ofReal_mul hell.le] using h


end WP.Spectral.RelativeGeodesic
