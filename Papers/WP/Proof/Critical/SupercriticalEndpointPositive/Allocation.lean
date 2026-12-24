import Papers.WP.Proof.Critical.SupercriticalEndpointPositive.MarkedPair
import Papers.WP.Proof.Critical.SupercriticalEndpointPositive.Tilt
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusComplete
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.ExceptionalScale

/-! Uniform positive-genus allocation bound in the actual endpoint regime. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace WP.V5.DenseGeometry.EndpointPositive
open Set WP.Analysis WP.RandomGeometry WP.TightSeparating

/-- The Q.1 two-positive-genus coefficient bound keeps the original smaller
side tilt, the full allocation and the exact power `epsilon^(r/2)`. -/
theorem positive_genus_allocation_endpoint (P : PsiTheory) :
    ∃ C c δ K : ℝ, 0 < C ∧ 0 < c ∧ 0 < δ ∧ 1 ≤ K ∧
      ∃ g₀ : ℕ, 17 ≤ g₀ ∧ ∀ g n : ℕ, g₀ ≤ g → K * (g : ℝ) ≤ n →
      ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i+j+r=g+1 →
      complexity i r ≤ complexity j r → ∀ v ∈ Icc (0 : ℝ) (δ * denseEpsilon g n),
      Real.exp (v * (complexity i r : ℝ)) * tiltedGenusAllocation P g n i j r v ≤
        C ^ r * Real.rpow (denseEpsilon g n) ((r : ℝ) / 2) / (g : ℝ) *
          Real.exp (-c * (complexity i r : ℝ)) / Real.sqrt (complexity i r : ℝ) := by
  obtain ⟨T,M,hT,_hM,htransfer⟩ := PositiveGenus.tilted_coefficient_transfer P
  obtain ⟨A,hA,hmarked⟩ := marked_pair_endpoint_bound P
  obtain ⟨a,B,x₀,_ha,hB,hx₀,hx₀c,htilt⟩ := tilt_bounds
  obtain ⟨y₀,hy₀,hy₀c,hunit⟩ := ExceptionalBridge.unit_window
  obtain ⟨K,hK,hwindow⟩ := GenusBridge.saddle_above (max x₀ y₀)
    (hx₀.trans_le (le_max_left _ _)) (max_lt hx₀c hy₀c)
  let c := Real.log 2 / 2
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let δ := min (1 / 4 : ℝ) (c / (1 + 3 * B))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hc (by positivity))
  let L := max B 1
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hP : 0 < physicalP := by change 0 < 2 * Real.pi ^ 2; positivity
  let Q := (32 * T * A * L) / x₀
  let R := (4 * L) / physicalP
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hR : 0 < R := by dsimp [R]; positivity
  let C := max Q 1 * max R 1
  have hC : 0 < C := by dsimp [C]; positivity
  let g₀ := max 17 (Nat.ceil M + 2)
  refine ⟨C,c,δ,max K 1,hC,hc,hδ,le_max_right _ _,g₀,le_max_left _ _,?_⟩
  intro g n hg hng i j r hi hj hr he hord v hv
  have hg17 : 17 ≤ g := (le_max_left _ _).trans hg
  have hg2 : 2 ≤ g := by omega
  have hgR : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hng' : K * (g : ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hgR.le).trans hng
  have hn_g_R : (g : ℝ) ≤ n := by
    have h := mul_le_mul_of_nonneg_right (le_max_right K 1) hgR.le
    simpa only [one_mul] using h.trans hng
  have hn_g : g ≤ n := by exact_mod_cast hn_g_R
  obtain ⟨hn2,hWin⟩ := hwindow g n hg2 hng'
  let x := primitiveSaddleX g n
  let ε := denseEpsilon g n
  have hx₁ : x ∈ Ioo x₀ xCritical := ⟨(le_max_left _ _).trans_lt hWin.1,hWin.2⟩
  have hx : x ∈ Ioo (0 : ℝ) xCritical := ⟨hx₀.trans hx₁.1,hx₁.2⟩
  have hy : x ∈ Ioo y₀ xCritical := ⟨(le_max_right _ _).trans_lt hWin.1,hWin.2⟩
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.2)
  have hε1 : ε ≤ 1 := sub_le_self _ (div_nonneg hx.1.le xCritical_pos_parameter.le)
  have hne : (n : ℝ) * ε ≤ 4 * (g : ℝ) :=
    (ExceptionalBridge.scale_point g n hg2 hn2 (hunit x hy).1 (hunit x hy).2).1
  have hv' : v ∈ Icc (0 : ℝ) ((1 - x / xCritical) / 4) := ⟨hv.1,by
    have h := mul_le_mul_of_nonneg_right (min_le_left (1 / 4 : ℝ) (c / (1 + 3 * B))) hε.le
    change v ≤ ε / 4
    linarith [hv.2,h]⟩
  obtain ⟨hb,hTilt⟩ := htilt x hx₁
  obtain ⟨ht,hρ,hZ⟩ := hTilt v hv'
  let J := 1 + 3 / 2 * (2 * B / ε)
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJε : J * ε ≤ 1 + 3 * B := by
    have h : J * ε = ε + 3 * B := by dsimp [J]; field_simp [hε.ne']
    rw [h]
    linarith
  have hvB : v ≤ c / (1 + 3 * B) * ε := hv.2.trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) hε.le)
  have hcut : J * v ≤ c := by
    calc
      _ ≤ J * (c / (1 + 3 * B) * ε) := mul_le_mul_of_nonneg_left hvB hJ.le
      _ = (J * ε) * (c / (1 + 3 * B)) := by ring
      _ ≤ (1 + 3 * B) * (c / (1 + 3 * B)) :=
        mul_le_mul_of_nonneg_right hJε (by positivity)
      _ = _ := by field_simp
  have hsize : M ≤ min (complexity g 1 : ℝ) ((n-1 : ℕ) : ℝ) := by
    have hceil : M ≤ (Nat.ceil M : ℝ) := Nat.le_ceil M
    have hgN : Nat.ceil M + 2 ≤ g := (le_max_right _ _).trans hg
    have hgC : (Nat.ceil M : ℝ) + 2 ≤ (g : ℝ) := by exact_mod_cast hgN
    have hnC : (Nat.ceil M : ℝ) ≤ ((n-1 : ℕ) : ℝ) := by
      exact_mod_cast (show Nat.ceil M ≤ n-1 by omega)
    refine le_min ?_ (hceil.trans hnC)
    rw [primitive_complexity g (by omega)]
    linarith
  have hsad : (2*(g:ℝ)-1)*Psi x=(n:ℝ)-1 := by
    simpa only [primitive_complexity g (by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
      using (WP.V5.Stage1.ShortFS3.source_saddle_spec g n hg2 hn2).2
  have hcoef := htransfer g n i j r hg17 hn2 hi hj hr he hord hsize x hx hsad v ht
  have hzu : endpointZ x ≤ L * Real.rpow ε (5 / 4 : ℝ) := hb.2.2.2.1.trans
    (mul_le_mul_of_nonneg_right (le_max_left B 1) (Real.rpow_nonneg hε.le (5 / 4 : ℝ)))
  have hρu : endpointRho x ≤ L * Real.sqrt ε := hb.2.1.trans
    (mul_le_mul_of_nonneg_right (le_max_left B 1) (Real.sqrt_nonneg ε))
  have hpair := hmarked g i j r hi hj hr he x v (2 * B / ε) L hx ht hv.1
    (by positivity) (le_max_right _ _) hzu hρu hρ hZ
  have hsum : complexity i r + complexity j r = 2*g-2 := by unfold complexity; omega
  have hai : 1 ≤ complexity i r := by unfold complexity; omega
  have hΓ := PositiveGenus.gamma_weight_pair_decay g (complexity i r) (complexity j r)
    hg2 hai hord hsum
  let H : ℝ := complexity i r
  have hH : 0 ≤ H := Nat.cast_nonneg _
  have hdecay : Real.exp (J*v*H) * Real.exp (-Real.log 2 * H) ≤ Real.exp (-c * H) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hcEq : Real.log 2 = 2 * c := by dsimp [c]; ring
    rw [hcEq]
    nlinarith only [mul_le_mul_of_nonneg_right hcut hH]
  have hnOver : (n : ℝ) * ε / x ≤ 4 * (g : ℝ) / x₀ := by
    calc
      _ ≤ (4 * (g : ℝ)) / x := div_le_div_of_nonneg_right hne hx.1.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hx₀ hx₁.1.le
  have hεpow : Real.rpow ε (1 + (r : ℝ) / 2) = ε * Real.rpow ε ((r : ℝ) / 2) := by
    simp only [Real.rpow_eq_pow]
    rw [Real.rpow_add hε,Real.rpow_one]
  have hε₁ : 0 ≤ Real.rpow ε (1 + (r : ℝ) / 2) := Real.rpow_nonneg hε.le _
  have hε₂ : 0 ≤ Real.rpow ε ((r : ℝ) / 2) := Real.rpow_nonneg hε.le _
  have hfac : 0 ≤ ((n : ℝ)/x)*(T/physicalP^r) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) hx.1.le)
      (div_nonneg hT.le (pow_nonneg hP.le r))
  have hfirst : Real.exp (v*H)*tiltedGenusAllocation P g n i j r v ≤
      ((n : ℝ)/x)*(T/physicalP^r)*
        (Real.exp (v*H)*(markedF P i r (x*Real.exp v)*markedF P j r x/markedF P g 1 x)) := by
    rw [PositiveGenus.actual_allocation_coefficient P g n i j r (by omega) hi hj hr he v]
    have hh := mul_le_mul_of_nonneg_left hcoef
      (mul_nonneg (Real.exp_pos (v*H)).le (div_nonneg (Nat.cast_nonneg n) (pow_nonneg hP.le r)))
    convert hh using 1 <;> ring
  calc
    _ ≤ _ := hfirst
    _ ≤ ((n : ℝ)/x)*(T/physicalP^r)*
        (A * L * (4 * L)^r * Real.rpow ε (1 + (r : ℝ) / 2) * Real.exp (J*v*H) *
          (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1))) :=
      mul_le_mul_of_nonneg_left hpair hfac
    _ ≤ ((n : ℝ)/x)*(T/physicalP^r)*
        (A * L * (4 * L)^r * Real.rpow ε (1 + (r : ℝ) / 2) * Real.exp (J*v*H) *
          (8 * Real.exp (-Real.log 2 * H) / ((g : ℝ)^2 * Real.sqrt H))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΓ (by positivity)) hfac
    _ = ((n : ℝ)*ε/x)*(8*T*A*L)*R^r*Real.rpow ε ((r : ℝ)/2)*
        (Real.exp (J*v*H)*Real.exp (-Real.log 2*H))/((g : ℝ)^2*Real.sqrt H) := by
      dsimp only [R]
      rw [hεpow,div_pow]
      ring
    _ ≤ (4*(g : ℝ)/x₀)*(8*T*A*L)*R^r*Real.rpow ε ((r : ℝ)/2)*
          Real.exp (-c*H)/((g : ℝ)^2*Real.sqrt H) := by
      gcongr
    _ = (Q*R^r)*Real.rpow ε ((r : ℝ)/2)/(g : ℝ)*Real.exp (-c*H)/Real.sqrt H := by
      dsimp only [Q]
      field_simp [hgR.ne']
      ring
    _ ≤ _ := by
      have hp := PositiveGenus.constant_power_absorption Q R hQ hR r hr
      gcongr

end WP.V5.DenseGeometry.EndpointPositive
