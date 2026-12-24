import Papers.WP.Proof.Geometry.CuspOpeningWedgeLipschitz
import Papers.WP.Proof.Geometry.ActualWeakGradient.RealLipschitz

/-! Distributional derivatives of the original interpolation on its actual
open wedge. The positive-height compact test support is treated by a Lipschitz
extension and the Mathlib Rademacher integration-by-parts formula. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.CuspOpening
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets

/-- The actual interpolation has its genuine distributional coordinate
gradient on the entire open wedge. The order is height then horizontal.
No differentiability assumption on the input trace survives the result. -/
theorem openingWedge_weak_gradient {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    let U := openingWedgeInterior d Y
    let F (p : Plane) := wedgeInterpolation d (logOpeningTrace f) p.2 p.1
    WeakGradientOn U (fun p => (F p : ℂ))
      (fun p => ((lineDeriv ℝ F p (1,0) : ℝ) : ℂ)) (fun p => ((lineDeriv ℝ F p (0,1) : ℝ) : ℂ)) := by
  let U := openingWedgeInterior d Y
  let F (p : Plane) := wedgeInterpolation d (logOpeningTrace f) p.2 p.1
  have hcompact (S : Set Plane) (hc : IsCompact S) (hs : S ⊆ U) :
      ∃ V : Set Plane, IsOpen V ∧ S ⊆ V ∧
        WeakGradientOn V (fun p => (F p : ℂ))
          (fun p => ((lineDeriv ℝ F p (1,0) : ℝ) : ℂ)) (fun p => ((lineDeriv ℝ F p (0,1) : ℝ) : ℂ)) := by
    obtain ⟨V,D,hV,hSV,hLip⟩ :=
      openingWedge_lipschitzOn_neighborhood_of_compact hd hDY hM hc hs
    exact ⟨V,hV,hSV,weakGradientOn_real_lipschitz hV hLip⟩
  exact weakGradientOn_of_compact_neighborhood hcompact

theorem lineDeriv_interpolation_height (d : ℝ) (trace : ℝ → ℝ) (p : Plane) :
    lineDeriv ℝ (fun q : Plane => wedgeInterpolation d trace q.2 q.1) p (1,0) =
      deriv (wedgeInterpolation d trace p.2) p.1 := by
  unfold lineDeriv
  simpa only [Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_eq_mul,mul_one,mul_zero,add_zero] using
    deriv_comp_const_add (wedgeInterpolation d trace p.2) p.1 0

theorem lineDeriv_interpolation_horizontal (d : ℝ) (trace : ℝ → ℝ) (p : Plane) :
    lineDeriv ℝ (fun q : Plane => wedgeInterpolation d trace q.2 q.1) p (0,1) =
      deriv (fun x => wedgeInterpolation d trace x p.1) p.2 := by
  unfold lineDeriv
  simpa only [Prod.smul_mk,Prod.fst_add,Prod.snd_add,smul_eq_mul,mul_one,mul_zero,add_zero] using
    deriv_comp_const_add (fun x => wedgeInterpolation d trace x p.1) p.2 0

/-- The energy in (O.6) is the energy of the actual weak gradient, on the
entire open wedge and for the original class of Lipschitz seam traces. -/
theorem openingWedge_weak_energy_le {d Y : ℝ} (hd : 0 < d)
    (hY : 0 ≤ Y) (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    let U := openingWedgeInterior d Y
    let F (p : Plane) := wedgeInterpolation d (logOpeningTrace f) p.2 p.1
    let gx (p : Plane) := ((lineDeriv ℝ F p (1,0) : ℝ) : ℂ)
    let gy (p : Plane) := ((lineDeriv ℝ F p (0,1) : ℝ) : ℂ)
    WeakGradientOn U (fun p => (F p : ℂ)) gx gy ∧
      (∫⁻ p in U, ENNReal.ofReal (‖gx p‖^2 + ‖gy p‖^2)) ≤
        ENNReal.ofReal (49 * ∫ y in (0:ℝ)..Y, wedgeEnergyDensity d (M:ℝ) y) := by
  refine ⟨openingWedge_weak_gradient hd hDY hM,?_⟩
  have hsub : openingWedgeInterior d Y ⊆ openingWedgeRegion d Y :=
    fun _ hp => ⟨Ioo_subset_Ioc_self hp.1,Ioo_subset_Icc_self hp.2⟩
  dsimp only
  simp_rw [lineDeriv_interpolation_height,lineDeriv_interpolation_horizontal,
    Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rw [show (fun p : Plane =>
      ENNReal.ofReal (deriv (wedgeInterpolation d (logOpeningTrace f) p.2) p.1 ^ 2 +
        deriv (fun x => wedgeInterpolation d (logOpeningTrace f) x p.1) p.2 ^ 2)) =
      (fun p => ENNReal.ofReal (wedgeGradientSquared d (logOpeningTrace f) p.2 p.1)) by
    funext p
    unfold wedgeGradientSquared
    congr 1
    exact add_comm _ _]
  exact (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl).trans
    (openingWedge_actual_energy_le_section_integral hd hY hDY hM)

end WP.V5.CuspOpening
