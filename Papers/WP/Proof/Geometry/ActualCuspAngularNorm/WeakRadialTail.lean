import Papers.WP.Proof.Analysis.CuspHardy.WeakRadialHalfLine
import Papers.WP.Proof.Geometry.ActualCuspAngularNorm.WeakRadialSlices

/-! Passing from the actual finite cusp bands to the full half-line. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.CuspAngularNorm

open MeasureTheory Filter Set WP.V5.Spectral.CuspHardy WP.V5.Stage1.CuspFourier
open scoped ENNReal _root_.Topology

private theorem memLp_radial_halfline_of_uniform_bands
    (ν : Measure ℝ) [SFinite ν] (d : ℝ × ℝ → ℂ) (E : ℝ≥0∞) (hE : E < ∞)
    (hBand : ∀ n : ℕ, let μ := (volume.restrict (Ioc 0 ((n : ℝ)+1))).prod ν
      MemLp d 2 μ ∧ (∫⁻ p, ENNReal.ofReal (‖d p‖^2) ∂μ) ≤ E) :
    MemLp d 2 ((volume.restrict (Ioi 0)).prod ν) := by
  let u (n : ℕ) : ℝ := (n : ℝ)+1
  let s (n : ℕ) : Set (ℝ × ℝ) := Ioc 0 (u n) ×ˢ univ
  let M := (volume : Measure ℝ).prod ν
  let V : Set (ℝ × ℝ) := (Ioi (0 : ℝ)) ×ˢ univ
  have hs : Monotone s := by
    intro i j h
    have hu : u i ≤ u j := add_le_add (Nat.cast_le.mpr h) le_rfl
    exact Set.prod_mono (Ioc_subset_Ioc le_rfl hu) le_rfl
  have hCover : (⋃ n, s n) = V := by
    ext p
    simp only [s,V,mem_iUnion,mem_prod,mem_Ioc,mem_Ioi,mem_univ,and_true]
    refine ⟨fun ⟨_,h,_⟩ => h,fun h => ?_⟩
    obtain ⟨j,hj⟩ := exists_nat_gt p.1
    exact ⟨j,h,hj.le.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hband (n : ℕ) : MemLp d 2 (M.restrict (s n)) ∧
      (∫⁻ p in s n, ENNReal.ofReal (‖d p‖^2) ∂M) ≤ E := by
    simpa only [Measure.restrict_prod_eq_prod_univ, M,s,u] using hBand n
  rw [Measure.restrict_prod_eq_prod_univ]
  change MemLp d 2 (M.restrict V)
  have hm : AEStronglyMeasurable d (M.restrict V) := by
    rw [←hCover]
    exact AEStronglyMeasurable.iUnion fun n => (hband n).1.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  refine ⟨hm.norm.pow 2,(hasFiniteIntegral_iff_norm _).mpr ?_⟩
  have hnorm (p : ℝ × ℝ) : ‖‖d p‖^2‖ = ‖d p‖^2 := Real.norm_of_nonneg (sq_nonneg _)
  simp_rw [hnorm]
  rw [←hCover,setLIntegral_iUnion_of_directed _ hs.directed_le]
  exact (iSup_le fun n => (hband n).2).trans_lt hE

/-- The actual finite-band realizations and a uniform bound from the same
ambient radial energy produce the original whole weak Hardy inequality.
There is one consistent physical trace at the waist on each section. -/
theorem ae_weak_radial_halfline_cusp_hardy_of_bands
    (b : ℝ) (hb : 0 < b) (ν : Measure ℝ) [IsFiniteMeasure ν]
    (f d : ℝ × ℝ → ℂ) (E : ℝ≥0∞) (hE : E < ∞)
    (hBand : ∀ n : ℕ, let μ := (volume.restrict (Ioc 0 ((n : ℝ)+1))).prod ν
      MemLp d 2 μ ∧ (∫⁻ p, ENNReal.ofReal (‖d p‖^2) ∂μ) ≤ E)
    (hLocal : ∀ n : ℕ, ∀ᵐ θ ∂ν, ∃ F : ℝ → ℝ,
      AbsolutelyContinuousOnInterval F 0 ((n : ℝ)+1) ∧
      F =ᵐ[volume.restrict (Ioc 0 ((n : ℝ)+1))] (fun u => (f (u,θ)).re) ∧
      deriv F =ᵐ[volume.restrict (Ioc 0 ((n : ℝ)+1))] (fun u => (d (u,θ)).re)) :
    ∀ᵐ θ ∂ν, ∃ F : ℝ → ℝ, (∀ R : ℝ, 0 ≤ R → AbsolutelyContinuousOnInterval F 0 R) ∧
      F =ᵐ[volume.restrict (Ioi 0)] (fun u => (f (u,θ)).re) ∧
      deriv F =ᵐ[volume.restrict (Ioi 0)] (fun u => (d (u,θ)).re) ∧
      IntegrableOn (massDensity b (fun u => (f (u,θ)).re)) (Ioi 0) ∧
      (∫ u in Ioi 0, b^2*(f (u,θ)).re^2/(1+b*u)^2) ≤
        2*b*(F 0)^2+8*(∫ u in Ioi 0, (d (u,θ)).re^2) := by
  have hd := memLp_radial_halfline_of_uniform_bands ν d E hE hBand
  have hθ := ae_slice_memLp hd
  filter_upwards [hθ,ae_all_iff.mpr hLocal] with θ hdθ hF
  exact weak_radial_halfline_cusp_hardy b hb (fun u => (f (u,θ)).re)
    (fun u => (d (u,θ)).re) hdθ.re hF

end WP.V5.Spectral.CuspAngularNorm
