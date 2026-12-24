import Mathlib.Analysis.Complex.PhragmenLindelof

/-! A polynomial distance-to-boundary estimate can be converted to a
polynomial growth estimate on a closed half-plane by the maximum modulus
principle on half-disks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3300000

open Filter Set Metric Bornology
open scoped Topology ComplexConjugate BigOperators

namespace WP.V5.Stage1.RegularizedHeat.EisensteinPhase

private theorem half_disk_arc_factor (R : ℝ) (hR : 0<R) (z : ℂ) (hz : ‖z‖=R) (hRe : 0≤z.re) :
    ‖1+(z/(R:ℂ))^2‖=2*z.re/R := by
  let u := z/(R:ℂ)
  have hu : ‖u‖=1 := by
    dsimp [u]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,hz,div_self hR.ne']
  have hUC : u*conj u=1 := by simp [Complex.mul_conj',hu]
  have hReU : 0≤u.re := by simp [u,div_nonneg hRe hR.le]
  change ‖1+u^2‖=_
  rw [show 1+u^2=u*(u+conj u) by rw [mul_add,hUC,pow_two,add_comm],
    norm_mul,hu,one_mul,Complex.add_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  simp [u,mul_div_assoc]

private theorem half_disk_diameter_factor (R : ℝ) (hR : 0<R) (z : ℂ)
    (hz : ‖z‖≤R) (hzr : z.re=0) : ‖1+(z/(R:ℂ))^2‖≤1 := by
  have he : z=(z.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [hzr,Complex.mul_re,Complex.mul_im]
  have hi : |z.im|≤R := (Complex.abs_im_le_norm z).trans hz
  have hB : |z.im/R|≤1 := by
    rw [abs_div,abs_of_pos hR]
    exact (div_le_iff₀ hR).mpr (by simpa using hi)
  have hSq : (z.im/R)^2≤1 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rwa [one_pow,sq_abs] at h
  have hQ : z/(R:ℂ) = ((z.im/R:ℝ):ℂ)*Complex.I := by
    conv_lhs => rw [he]
    rw [Complex.ofReal_div]
    ring
  rw [hQ,mul_pow,Complex.I_sq,mul_neg_one,←Complex.ofReal_pow,←Complex.ofReal_neg,
    ←Complex.ofReal_one,←Complex.ofReal_add,Complex.norm_real,Real.norm_of_nonneg (by linarith)]
  linarith [sq_nonneg (z.im/R)]

/-- Multiplication by the two vanishing factors at the corners of a large
half-disk removes the singular distance factor from the boundary estimate. -/
theorem polynomial_right_half_plane_bound_of_interior_distance_bound
    (f : ℂ→ℂ) (hf : DiffContOnCl ℂ f {z | 0<z.re})
    (C : ℝ) (hC : 0≤C) (m n : ℕ)
    (hGrowth : ∀ z : ℂ, 0<z.re → ‖f z‖ ≤ C*(1+‖z‖)^m/(z.re)^n)
    (hBoundary : ∀ t : ℝ, ‖f ((t:ℂ)*Complex.I)‖≤1) :
    ∃ D : ℝ, 0≤D ∧ ∀ z : ℂ, 0<z.re → ‖f z‖≤D*(1+‖z‖)^m := by
  let D := max 1 (C*2^n) * 3^m / (3/4)^n
  have hDn : 0≤D := by positivity
  refine ⟨D,hDn,fun z hz => ?_⟩
  let R := 2*(1+‖z‖)
  have hR : 0<R := by positivity
  have hR1 : 1≤R := by unfold R; linarith [norm_nonneg z]
  let U := {w : ℂ | 0<w.re} ∩ ball 0 R
  let p (w : ℂ) := (1+(w/(R:ℂ))^2)^n
  let K := max 1 (C*2^n)*(1+R)^m
  have hOpen : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ball
  have hReIncl : {w : ℂ | 0<w.re} ⊆ {w : ℂ | 0≤w.re} := by
    intro w hw
    exact (show 0<w.re from hw).le
  have hClose : closure U ⊆ {w : ℂ | 0≤w.re} ∩ closedBall 0 R :=
    closure_minimal (inter_subset_inter hReIncl ball_subset_closedBall)
      ((isClosed_le continuous_const Complex.continuous_re).inter isClosed_closedBall)
  have hfU := hf.mono (inter_subset_left : U ⊆ {w : ℂ | 0<w.re})
  have hp : Differentiable ℂ p := by unfold p; fun_prop
  have hfn : DiffContOnCl ℂ (fun w => f w * p w) U :=
    ⟨fun w hw => (hfU.1 w hw).mul (hp w).differentiableWithinAt,
      hfU.2.mul hp.continuous.continuousOn⟩
  have hFront (w : ℂ) (hw : w∈frontier U) : ‖f w*p w‖≤K := by
    have hCl := hClose (frontier_subset_closure hw)
    have hR'w : ‖w‖≤R := by simpa [mem_closedBall,dist_zero_right] using hCl.2
    have hRw : 0≤w.re := hCl.1
    by_cases he : w.re=0
    · have hw0 : w=(w.im:ℂ)*Complex.I := by apply Complex.ext <;> simp [he,Complex.mul_re,Complex.mul_im]
      have hB : ‖f w‖≤1 := hw0 ▸ hBoundary w.im
      have hP : ‖p w‖≤1 := by
        unfold p
        rw [norm_pow]
        simpa only [one_pow] using
          pow_le_pow_left₀ (norm_nonneg _) (half_disk_diameter_factor R hR w hR'w he) n
      rw [norm_mul]
      have hK : 1≤K := one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (one_le_pow₀ (by linarith : 1≤1+R))
      exact (mul_le_mul hB hP (norm_nonneg _) zero_le_one).trans (by simpa using hK)
    · have hPos : 0<w.re := lt_of_le_of_ne hRw (Ne.symm he)
      have hwR : ‖w‖=R := by
        apply le_antisymm hR'w
        by_contra! ht
        have hwU : w∈U := ⟨hPos,by simpa [mem_ball,dist_zero_right] using ht⟩
        exact (Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hOpen)) hw hwU
      unfold p
      rw [norm_mul,norm_pow,half_disk_arc_factor R hR w hwR hRw]
      have hN : (0:ℝ)≤(2*w.re/R)^n := by positivity
      calc
        _ ≤ (C*(1+‖w‖)^m/(w.re)^n)*(2*w.re/R)^n :=
          mul_le_mul_of_nonneg_right (hGrowth w hPos) hN
        _ = (C*2^n)*((1+R)^m)/(R^n) := by
          rw [hwR,div_pow,mul_pow]
          field_simp [hR.ne',hPos.ne']
        _ ≤ K := by
          have hP : (1:ℝ)≤R^n := one_le_pow₀ hR1
          have hx : 0≤(C*2^n)*((1+R)^m) := by positivity
          exact (div_le_self hx hP).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hzU : z∈U := ⟨hz,by simp [mem_ball,dist_zero_right,R];linarith [norm_nonneg z]⟩
  have hCore := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_right)
    hfn hFront (subset_closure hzU)
  have hRatio : ‖z/(R:ℂ)‖≤1/2 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hR.le,div_le_iff₀ hR]
    unfold R
    linarith
  have hFactor : (3/4:ℝ)≤‖1+(z/(R:ℂ))^2‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-(z/(R:ℂ))^2)
    rw [norm_one,norm_neg,norm_pow,sub_neg_eq_add] at h
    have hSq := pow_le_pow_left₀ (norm_nonneg _) hRatio 2
    exact (by linarith only [hSq] : (3/4:ℝ)≤1-‖z/(R:ℂ)‖^2).trans h
  have hzle : ‖f z‖*((3/4:ℝ)^n)≤K := by
    unfold p at hCore
    rw [norm_mul,norm_pow] at hCore
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hFactor n) (norm_nonneg _)).trans hCore
  have hRpow : (1+R)^m≤3^m*(1+‖z‖)^m := by
    rw [←mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    unfold R
    linarith [norm_nonneg z]
  have hzle := (le_div_iff₀ (by positivity : 0<(3/4:ℝ)^n)).mpr hzle
  calc
    _ ≤ K/(3/4)^n := hzle
    _ ≤ D*(1+‖z‖)^m := by
      unfold K D
      rw [div_mul_eq_mul_div,mul_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hRpow (by positivity)) (by positivity)

/-- Boundedness on the positive real axis and the original unit boundary
bound imply unit norm throughout the right half-plane. -/
theorem norm_le_one_right_half_plane_of_interior_distance_bound
    (f : ℂ→ℂ) (hf : DiffContOnCl ℂ f {z | 0<z.re})
    (C : ℝ) (hC : 0≤C) (m n : ℕ)
    (hGrowth : ∀ z : ℂ, 0<z.re → ‖f z‖ ≤ C*(1+‖z‖)^m/(z.re)^n)
    (hAxis : IsBoundedUnder (· ≤ ·) atTop fun x : ℝ => ‖f x‖)
    (hBoundary : ∀ t : ℝ, ‖f ((t:ℂ)*Complex.I)‖≤1)
    {z : ℂ} (hz : 0≤z.re) : ‖f z‖≤1 := by
  obtain ⟨D,hD,hBound⟩ := polynomial_right_half_plane_bound_of_interior_distance_bound
    f hf C hC m n hGrowth hBoundary
  have hExp : ∃ a < (2:ℝ), ∃ B,
      f =O[cobounded ℂ ⊓ 𝓟 {z : ℂ | 0<z.re}] fun z => Real.exp (B*‖z‖^a) := by
    refine ⟨1,by norm_num,(m:ℝ),Asymptotics.IsBigO.of_bound D ?_⟩
    have hRe : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | 0<z.re}, 0<z.re :=
      (show ∀ᶠ z : ℂ in 𝓟 {z : ℂ | 0<z.re}, 0<z.re by simp).filter_mono inf_le_right
    filter_upwards [hRe] with z hz
    have hBase : 1+‖z‖≤Real.exp ‖z‖ := by simpa [add_comm] using Real.add_one_le_exp ‖z‖
    have hPower := pow_le_pow_left₀ (by positivity : 0≤1+‖z‖) hBase m
    rw [←Real.exp_nat_mul] at hPower
    simp only [Real.rpow_one,Real.norm_eq_abs,Real.abs_exp]
    exact (hBound z hz).trans (mul_le_mul_of_nonneg_left hPower hD)
  exact PhragmenLindelof.right_half_plane_of_bounded_on_real hf hExp hAxis hBoundary hz

#print axioms polynomial_right_half_plane_bound_of_interior_distance_bound
#print axioms norm_le_one_right_half_plane_of_interior_distance_bound

end WP.V5.Stage1.RegularizedHeat.EisensteinPhase
