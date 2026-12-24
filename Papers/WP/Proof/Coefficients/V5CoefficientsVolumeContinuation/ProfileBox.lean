import Papers.WP.Proof.Coefficients.V5CoefficientsVolumeContinuation.ClosedLipschitz

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.Continuation
open Set Filter MeasureTheory WP.Analysis WP.BoundaryConvolution WP.Task2.CoefficientsWindows
open scoped Topology

def realBoundaryKernel (j : ℕ) (u : ℝ) : ℝ := (translationKernel j (u:ℂ)).re

lemma realBoundaryKernel_continuous (j : ℕ) : Continuous (realBoundaryKernel j) := by
  have hc : Continuous (translationKernel j) := continuous_iff_continuousAt.mpr
    (fun z => (translationKernel_analyticAt j z).continuousAt)
  exact Complex.continuous_re.comp (hc.comp Complex.continuous_ofReal)

lemma realBoundaryKernel_derivative (j : ℕ) (u : ℝ) :
    HasDerivAt (realBoundaryKernel j) (realBoundaryKernel (j+1) u) u :=
  (translationKernel_hasDerivAt j (u:ℂ)).real_of_complex

lemma realBoundaryKernel_lipschitz (U : ℝ) : ∃ D : ℝ,0<D ∧
    ∀ u∈Icc (0:ℝ) U,∀ v∈Icc (0:ℝ) U,
      |realBoundaryKernel 0 v-realBoundaryKernel 0 u|≤D*|v-u| := by
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (realBoundaryKernel_continuous 1).continuousOn
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro u hu v hv
  have h := (convex_Icc (0:ℝ) U).norm_image_sub_le_of_norm_hasDerivWithin_le (C:=max 1 D)
    (fun x _ => (realBoundaryKernel_derivative 0 x).hasDerivWithinAt)
    (fun x hx => (hD x hx).trans (le_max_right 1 D)) hu hv
  simpa only [Real.norm_eq_abs] using h

lemma closed_stationary_bounds (Y : ℝ) (hY : Y∈Icc (0:ℝ) y₀) :
    Y≤T Y ∧ T Y≤Real.pi^2/4 := by
  by_cases he : Y=y₀
  · subst Y
    simp only [T,ite_true,le_refl,true_and]
    have := Real.pi_gt_three
    nlinarith [y₀_lt_three_halves]
  · have hi : Y∈Ico (0:ℝ) y₀ := ⟨hY.1,lt_of_le_of_ne hY.2 he⟩
    exact ⟨hY.2.trans (stationary_root Y hi).1.1.le,(stationary_root Y hi).1.2⟩

lemma boundary_kernel_argument (t t₀ Y s : ℝ) (ht : 0≤t) (htt : t≤t₀)
    (hY : Y∈Icc (0:ℝ) y₀) (hs : s∈Icc (0:ℝ) 1) :
    t*(T Y-Delta Y*s^2)∈Icc (0:ℝ) (t₀*(Real.pi^2/4)) := by
  have hD : 0≤Delta Y := by have := (closed_root_bounds Y hY).1;linarith
  have hs2 : s^2≤1 := pow_le_one₀ hs.1 hs.2
  have harg : 0≤T Y-Delta Y*s^2 := by
    have he : T Y-Delta Y=Y := by unfold Delta;ring
    nlinarith [mul_nonneg hD (sub_nonneg.mpr hs2),hY.1]
  refine ⟨mul_nonneg ht harg,?_⟩
  calc
    _≤t*(Real.pi^2/4) := mul_le_mul_of_nonneg_left
      (le_trans (by nlinarith [mul_nonneg hD (sq_nonneg s)]) (closed_stationary_bounds Y hY).2) ht
    _≤_ := mul_le_mul_of_nonneg_right htt (by positivity)

lemma boundary_kernel_argument_lipschitz (t t₀ x y s : ℝ) (ht : 0≤t) (htt : t≤t₀)
    (hx : x∈Icc (0:ℝ) y₀) (hy : y∈Icc (0:ℝ) y₀) (hs : s∈Icc (0:ℝ) 1) :
    |t*(T y-Delta y*s^2)-t*(T x-Delta x*s^2)|≤t₀*|y-x| := by
  have hs2 : s^2≤1 := pow_le_one₀ hs.1 hs.2
  have h1s : 0≤1-s^2 := sub_nonneg.mpr hs2
  have he : t*(T y-Delta y*s^2)-t*(T x-Delta x*s^2)=
      t*((1-s^2)*(T y-T x)+s^2*(y-x)) := by unfold Delta;ring
  rw [he,abs_mul,abs_of_nonneg ht]
  calc
    _≤t*(|(1-s^2)*(T y-T x)|+|s^2*(y-x)|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) ht
    _=t*((1-s^2)*|T y-T x|+s^2*|y-x|) := by
      rw [abs_mul,abs_mul,abs_of_nonneg h1s,abs_of_nonneg (sq_nonneg s)]
    _≤t*((1-s^2)*|y-x|+s^2*|y-x|) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (closed_stationary_lipschitz x y hx hy) h1s) le_rfl) ht
    _=t*|y-x| := by ring
    _≤_ := mul_le_mul_of_nonneg_right htt (abs_nonneg _)

lemma boundaryFactor_kernel_integral (Y L : ℝ) (hY : Y∈Icc (0:ℝ) y₀) :
    boundaryFactor Y L=∫ s : ℝ in (0)..1,
      realBoundaryKernel 0 ((L^2/(4*Real.pi^2))*(T Y-Delta Y*s^2)) := by
  unfold boundaryFactor
  apply intervalIntegral.integral_congr
  intro s hs
  have hss : s∈Icc (0:ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using hs
  have harg : 0≤T Y-Delta Y*s^2 := by
    have h := boundary_kernel_argument 1 1 Y s (by norm_num) le_rfl hY hss
    simpa only [one_mul] using h.1
  simpa only [realBoundaryKernel,Complex.ofReal_mul,Complex.ofReal_div] using boundary_I₀_translation L _ harg

lemma boundaryFactor_closed_lipschitz (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ K : ℝ,0≤K ∧ ∀ L∈Icc (0:ℝ) L₀,∀ x∈Icc (0:ℝ) y₀,∀ y∈Icc (0:ℝ) y₀,
      |boundaryFactor y L-boundaryFactor x L|≤K*|y-x| := by
  let t₀ : ℝ := L₀^2/(4*Real.pi^2)
  have ht₀ : 0≤t₀ := by dsimp [t₀];positivity
  obtain ⟨D,hD,hLip⟩ := realBoundaryKernel_lipschitz (t₀*(Real.pi^2/4))
  refine ⟨D*t₀,mul_nonneg hD.le ht₀,?_⟩
  intro L hL x hx y hy
  let t : ℝ := L^2/(4*Real.pi^2)
  have ht : 0≤t := by dsimp [t];positivity
  have htt : t≤t₀ := div_le_div_of_nonneg_right
    ((sq_le_sq₀ hL.1 hL₀).mpr hL.2) (by positivity)
  have hfun (Y : ℝ) : Continuous (fun s : ℝ => realBoundaryKernel 0 (t*(T Y-Delta Y*s^2))) :=
    (realBoundaryKernel_continuous 0).comp (by fun_prop)
  rw [boundaryFactor_kernel_integral y L hy,boundaryFactor_kernel_integral x L hx,
    ←intervalIntegral.integral_sub ((hfun y).intervalIntegrable 0 1) ((hfun x).intervalIntegrable 0 1)]
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const
    (a:=(0:ℝ)) (b:=1) (f:=fun s => realBoundaryKernel 0 (t*(T y-Delta y*s^2))-
      realBoundaryKernel 0 (t*(T x-Delta x*s^2))) (C:=D*t₀*|y-x|) (fun s hs => by
      have hss : s∈Icc (0:ℝ) 1 := by
        have hso : s∈Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using hs
        exact ⟨hso.1.le,hso.2⟩
      have hb := hLip (t*(T x-Delta x*s^2)) (boundary_kernel_argument t t₀ x s ht htt hx hss)
        (t*(T y-Delta y*s^2)) (boundary_kernel_argument t t₀ y s ht htt hy hss)
      have ha := boundary_kernel_argument_lipschitz t t₀ x y s ht htt hx hy hss
      simpa only [Real.norm_eq_abs,mul_assoc] using hb.trans (mul_le_mul_of_nonneg_left ha hD.le))
  simpa only [sub_zero,abs_one,mul_one,Real.norm_eq_abs] using hh

lemma boundary_profile_box_regular_proof (L₀ : ℝ) (hL₀ : 0≤L₀) :
    ∃ C : ℝ,0<C ∧ ∀ Y∈Icc (0:ℝ) y₀,∀ L∈Icc (0:ℝ) L₀,
      1≤boundaryFactor Y L ∧ boundaryFactor Y L≤C ∧
      |derivWithin (fun u => boundaryFactor u L) (Icc (0:ℝ) y₀) Y|≤C := by
  obtain ⟨B,hB,hbound⟩ := boundaryFactor_uniform_compact_bound L₀
  obtain ⟨K,hK,hLip⟩ := boundaryFactor_closed_lipschitz L₀ hL₀
  refine ⟨B+K+1,by linarith,?_⟩
  intro Y hY L hL
  refine ⟨one_le_boundaryFactor Y L,(hbound Y hY L hL).trans (by linarith),?_⟩
  exact (norm_derivWithin_le_of_closed_lipschitz (fun u => boundaryFactor u L) 0 y₀ K y₀_pos hK
    (hLip L hL) Y hY).trans (by linarith)

end WP.V5.CoefficientsVolume.Continuation
