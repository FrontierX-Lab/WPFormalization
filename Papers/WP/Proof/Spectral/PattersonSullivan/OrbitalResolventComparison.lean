import Papers.WP.Proof.Spectral.PattersonSullivan.OrbitalResolventForcing
import Math.Analysis.Superharmonic.LocalMinimum

/-! A positive slower radial supersolution controls the original finite
Poincaré sums by the minimum principle on the actual hyperbolic plane. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set Filter Metric InnerProductSpace
open scoped UpperHalfPlane MatrixGroups Topology Laplacian

namespace WP.V5.Spectral.PattersonSullivan
open WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving

private theorem isOpen_actualHalfPlane : IsOpen ActualPDE.upperHalfPlaneSet :=
  isOpen_lt continuous_const Complex.continuous_im

private theorem centeredKernel_contDiffOn (p : ℍ) (s : ℝ) :
    ContDiffOn ℝ 2 (centeredKernel p s) ActualPDE.upperHalfPlaneSet :=
  fun _ hz => (centeredKernel_contDiffAt p s hz 2).contDiffWithinAt

private theorem centeredKernel_pos (p z : ℍ) (s : ℝ) : 0 < centeredKernel p s z := by
  rw [centeredKernel_eq]
  exact Real.rpow_pos_of_pos (Real.cosh_pos _) _

private theorem shiftedPlaneLaplacian_sub (lam : ℝ) {U V : ℂ → ℝ} (z : ℍ)
    (hU : ContDiffOn ℝ 2 U ActualPDE.upperHalfPlaneSet)
    (hV : ContDiffOn ℝ 2 V ActualPDE.upperHalfPlaneSet) :
    shiftedPlaneLaplacian lam (U-V) z =
      shiftedPlaneLaplacian lam U z-shiftedPlaneLaplacian lam V z := by
  have hz := isOpen_actualHalfPlane.mem_nhds (show (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet from z.im_pos)
  unfold shiftedPlaneLaplacian
  rw [(hU.contDiffAt hz).laplacian_sub (hV.contDiffAt hz)]
  simp only [Pi.sub_apply]
  ring

private theorem shiftedPlaneLaplacian_smul (lam m : ℝ) {U : ℂ → ℝ} (z : ℍ)
    (hU : ContDiffOn ℝ 2 U ActualPDE.upperHalfPlaneSet) :
    shiftedPlaneLaplacian lam (m • U) z = m * shiftedPlaneLaplacian lam U z := by
  have hz := isOpen_actualHalfPlane.mem_nhds (show (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet from z.im_pos)
  unfold shiftedPlaneLaplacian
  rw [laplacian_smul m (hU.contDiffAt hz)]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

private theorem shiftedPlaneLaplacian_sum {ι : Type*} (lam : ℝ) (S : Finset ι)
    (F : ι → ℂ → ℝ) (z : ℍ)
    (hF : ∀ i ∈ S, ContDiffOn ℝ 2 (F i) ActualPDE.upperHalfPlaneSet) :
    shiftedPlaneLaplacian lam (∑ i ∈ S, F i) z =
      ∑ i ∈ S, shiftedPlaneLaplacian lam (F i) z := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [shiftedPlaneLaplacian,show (0 : ℂ → ℝ) = fun _ => 0 from rfl,laplacian_const]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have hA := hF i (Finset.mem_insert_self _ _)
    have hB := fun j hj => hF j (Finset.mem_insert_of_mem hj)
    have hBC : ContDiffOn ℝ 2 (∑ j ∈ S, F j) ActualPDE.upperHalfPlaneSet := by
      exact (ContDiffOn.sum hB).congr (fun x _ => by rw [Finset.sum_apply])
    have hz := isOpen_actualHalfPlane.mem_nhds
      (show (z : ℂ) ∈ ActualPDE.upperHalfPlaneSet from z.im_pos)
    rw [← ih hB]
    unfold shiftedPlaneLaplacian
    rw [(hA.contDiffAt hz).laplacian_add (hBC.contDiffAt hz)]
    simp only [Pi.add_apply]
    ring

private theorem centeredKernel_div_le {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (p z : ℍ) :
    centeredKernel p s z / centeredKernel UpperHalfPlane.I t z ≤
      ((2:ℝ)^s*Real.exp (s*dist UpperHalfPlane.I p)) *
        Real.exp ((t-s)*dist UpperHalfPlane.I z) := by
  let d := dist UpperHalfPlane.I z
  let r := dist UpperHalfPlane.I p
  have hTri : d ≤ r+dist p z := dist_triangle _ _ _
  have hA : 0 ≤ (2:ℝ)^s := Real.rpow_nonneg two_pos.le _
  have hS := centeredKernel_comparison hs p z
  have hT := centeredKernel_comparison ht UpperHalfPlane.I z
  have hT₀ := centeredKernel_pos UpperHalfPlane.I z t
  have hE : Real.exp (-s*dist p z) ≤ Real.exp (s*r-s*d) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hTri)])
  calc
    _ ≤ ((2:ℝ)^s*Real.exp (s*r-s*d))/Real.exp (-t*d) := by
      apply div_le_div₀ (by positivity) (hS.2.trans (mul_le_mul_of_nonneg_left hE hA))
        (Real.exp_pos _) hT.1
    _ = _ := by
      rw [mul_div_assoc,← Real.exp_sub,mul_assoc,← Real.exp_add]
      congr 2
      ring

theorem finite_orbitKernel_sum_le_of_shiftedPlaneLaplacian {G : Subgroup SL(2,ℝ)}
    {t s : ℝ} (ht : 0 < t) (hts : t < s) (U : ℂ → ℝ)
    (hU : ContDiffOn ℝ 2 U ActualPDE.upperHalfPlaneSet)
    (hU₀ : ∀ z : ℍ, 0 ≤ U (z : ℂ)) (S : Finset G)
    (hD : ∀ z : ℍ, (∑ g ∈ S, shiftedPlaneLaplacian (t*(1-t))
      (centeredKernel (g • UpperHalfPlane.I) s) z) ≤ shiftedPlaneLaplacian (t*(1-t)) U z)
    (z : ℍ) :
    (∑ g ∈ S, orbitKernel G s g z) ≤ U (z : ℂ) := by
  classical
  let K := centeredKernel UpperHalfPlane.I t
  let F (g : G) := centeredKernel (g • UpperHalfPlane.I) s
  let FS : ℂ → ℝ := ∑ g ∈ S, F g
  let V := U-FS
  let L (w : ℍ) := V (w : ℂ)/K (w : ℂ)
  let lam := t*(1-t)
  have hF (g : G) : ContDiffOn ℝ 2 (F g) ActualPDE.upperHalfPlaneSet := centeredKernel_contDiffOn _ _
  have hFS : ContDiffOn ℝ 2 FS ActualPDE.upperHalfPlaneSet := by
    exact (ContDiffOn.sum (s := S) (fun g _ => hF g)).congr
      (fun x _ => by simp only [FS,Finset.sum_apply,F])
  have hV : ContDiffOn ℝ 2 V ActualPDE.upperHalfPlaneSet := hU.sub hFS
  have hK : ContDiffOn ℝ 2 K ActualPDE.upperHalfPlaneSet := centeredKernel_contDiffOn _ _
  have hK₀ (w : ℍ) : 0 < K (w : ℂ) := centeredKernel_pos _ _ _
  have hL : Continuous L := by
    apply Continuous.div (hV.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun w => w.im_pos))
      (hK.continuousOn.comp_continuous UpperHalfPlane.continuous_coe (fun w => w.im_pos))
    exact fun w => (hK₀ w).ne'
  by_contra! hContra
  have hNeg : L z < 0 := by
    apply (div_lt_iff₀ (hK₀ z)).mpr
    simp only [zero_mul,V,Pi.sub_apply,FS,Finset.sum_apply,F]
    exact sub_neg.mpr hContra
  let C := ∑ g ∈ S, (2:ℝ)^s * Real.exp (s*dist UpperHalfPlane.I (g • UpperHalfPlane.I))
  have hBound (w : ℍ) : FS (w : ℂ)/K (w : ℂ) ≤ C*Real.exp ((t-s)*dist UpperHalfPlane.I w) := by
    simp only [FS,Finset.sum_apply,Finset.sum_div,C,Finset.sum_mul]
    exact Finset.sum_le_sum (fun g _ => centeredKernel_div_le ht.le (ht.le.trans hts.le) _ _)
  have hLim : Tendsto (fun r : ℝ => C * Real.exp ((t-s)*r)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply,id_eq] using
      (Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hts) tendsto_id)).const_mul C
  obtain ⟨R,hR⟩ := eventually_atTop.mp (hLim.eventually (gt_mem_nhds (neg_pos.mpr hNeg)))
  let Q := closedBall UpperHalfPlane.I (max R (dist z UpperHalfPlane.I))
  have hZQ : z ∈ Q := mem_closedBall.mpr (le_max_right _ _)
  obtain ⟨w,hw,hwM⟩ := (isCompact_closedBall UpperHalfPlane.I _).exists_isMinOn
    (show Q.Nonempty from ⟨z,hZQ⟩) hL.continuousOn
  have hwMin (p : ℍ) : L w ≤ L p := by
    by_cases hp : p ∈ Q
    · exact hwM hp
    · have hpR : R ≤ dist UpperHalfPlane.I p := by
        have hlt : max R (dist z UpperHalfPlane.I) < dist p UpperHalfPlane.I :=
          lt_of_not_ge (fun he => hp (mem_closedBall.mpr he))
        exact (le_max_left _ _).trans (hlt.le.trans_eq (dist_comm _ _))
      have hSmall : FS (p : ℂ)/K (p : ℂ) < -L z := (hBound p).trans_lt (hR _ hpR)
      have hLP : L z < L p := by
        have hNonneg : 0 ≤ U (p : ℂ)/K (p : ℂ) := div_nonneg (hU₀ p) (hK₀ p).le
        change L z < (U (p : ℂ)-FS (p : ℂ))/K (p : ℂ)
        rw [sub_div]
        linarith
      exact (hwM hZQ).trans hLP.le
  let m := L w
  have hm : m < 0 := (hwMin z).trans_lt hNeg
  let W : ℂ → ℝ := V-m • K
  have hW : ContDiffOn ℝ 2 W ActualPDE.upperHalfPlaneSet := hV.sub (hK.const_smul m)
  have hW₀ : W (w : ℂ) = 0 := by
    change V (w : ℂ)-m*K (w : ℂ) = 0
    rw [show m = V (w : ℂ)/K (w : ℂ) from rfl,div_mul_cancel₀ _ (hK₀ w).ne',sub_self]
  have hWM : IsLocalMin W (w : ℂ) := by
    filter_upwards [isOpen_actualHalfPlane.mem_nhds
      (show (w : ℂ) ∈ ActualPDE.upperHalfPlaneSet from w.im_pos)] with p hp
    let y : ℍ := ⟨p,hp⟩
    have h := (le_div_iff₀ (hK₀ y)).mp (hwMin y)
    rw [hW₀]
    exact sub_nonneg.mpr h
  have hMin : 0 ≤ Δ W (w : ℂ) :=
    WP.Analysis.laplacian_nonneg_of_localMin ActualPDE.upperHalfPlaneSet isOpen_actualHalfPlane hW
      w.im_pos hWM
  have hShift_W : shiftedPlaneLaplacian lam W w ≤ 0 := by
    unfold shiftedPlaneLaplacian
    rw [hW₀,mul_zero,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hMin
  have hShift_V : 0 ≤ shiftedPlaneLaplacian lam V w := by
    unfold V
    rw [shiftedPlaneLaplacian_sub lam w hU hFS,sub_nonneg]
    unfold FS
    rw [shiftedPlaneLaplacian_sum lam S F w (fun g _ => hF g)]
    exact hD w
  have hShift_K : 0 < shiftedPlaneLaplacian lam K w := by
    unfold K
    rw [shiftedPlaneLaplacian_centeredKernel,show t*(1-t)-lam=0 from sub_self _,zero_mul,zero_add]
    exact mul_pos (mul_pos ht (by linarith)) (centeredKernel_pos _ _ _)
  have hShift_eq : shiftedPlaneLaplacian lam W w =
      shiftedPlaneLaplacian lam V w - m*shiftedPlaneLaplacian lam K w := by
    unfold W
    have hKm : ContDiffOn ℝ 2 (m • K) ActualPDE.upperHalfPlaneSet := hK.const_smul m
    rw [shiftedPlaneLaplacian_sub lam w hV hKm,shiftedPlaneLaplacian_smul lam m w hK]
  linarith only [hShift_W,hShift_V,hShift_eq,mul_neg_of_neg_of_pos hm hShift_K]

theorem liftPoincareConverges_of_shiftedPlaneLaplacian {G : Subgroup SL(2,ℝ)}
    {t s : ℝ} (ht : 0 < t) (hts : t < s) (U : ℂ → ℝ)
    (hU : ContDiffOn ℝ 2 U ActualPDE.upperHalfPlaneSet)
    (hU₀ : ∀ z : ℍ, 0 ≤ U (z : ℂ))
    (hD : ∀ (S : Finset G) (z : ℍ), (∑ g ∈ S, shiftedPlaneLaplacian (t*(1-t))
      (centeredKernel (g • UpperHalfPlane.I) s) z) ≤ shiftedPlaneLaplacian (t*(1-t)) U z) :
    liftPoincareConverges G s := by
  have hSum : Summable (fun g => orbitKernel G s g UpperHalfPlane.I) :=
    summable_of_sum_le (fun g => (orbitKernel_pos G s g _).le) (fun S =>
      finite_orbitKernel_sum_le_of_shiftedPlaneLaplacian ht hts U hU hU₀ S (hD S) _)
  apply hSum.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
  intro g
  simpa only [orbitKernel,dist_comm] using
    (centeredKernel_comparison (ht.le.trans hts.le) (g • UpperHalfPlane.I) UpperHalfPlane.I).1

#print axioms finite_orbitKernel_sum_le_of_shiftedPlaneLaplacian
#print axioms liftPoincareConverges_of_shiftedPlaneLaplacian

end WP.V5.Spectral.PattersonSullivan
