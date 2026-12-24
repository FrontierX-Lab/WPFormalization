import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusPointMass
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.PositiveGenusRatio
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCompactMoment
import Papers.WP.Proof.Analysis.V5NormalizedRadius.ScalarRadiusGeometry
import Papers.WP.Proof.V5.ShortCurves.Proofs.FS3.SaddleScalars

set_option autoImplicit false
set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.DenseGeometry.PositiveGenus
open Set Filter WP.Analysis WP.RandomGeometry WP.TightSeparating
open scoped Topology

lemma compact_saddle_n_over_x (M : ℝ) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ g n : ℕ, 2 ≤ g → 2 ≤ n → (n:ℝ) ≤ M*(g:ℝ) →
      (n:ℝ)/primitiveSaddleX g n ≤ K*(g:ℝ) := by
  obtain ⟨K,hK,hmean⟩ := WP.V5.Stage1.NormalizedRadius.truncated_mean_upper
  refine ⟨4*K*max M 1,by positivity,?_⟩
  intro g n hg hn hng
  have hs := WP.V5.Stage1.ShortFS3.source_saddle_spec g n hg hn
  have hg1 : 1 ≤ g := by omega
  have hsad : (2*(g:ℝ)-1)*Psi (primitiveSaddleX g n)=(n:ℝ)-1 := by
    simpa only [primitive_complexity g hg1,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hs.2
  have hgR : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hnR : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hψ := WP.V5.Stage1.NormalizedRadius.actual_mean_pos _ hs.1
  have hψM : Psi (primitiveSaddleX g n) ≤ M := by nlinarith
  have hψmin : Psi (primitiveSaddleX g n) ≤ max M 1*min 1 (Psi (primitiveSaddleX g n)) := by
    by_cases hp : Psi (primitiveSaddleX g n) ≤ 1
    · rw [min_eq_right hp]
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right M 1) hψ.le]
    · rw [min_eq_left (le_of_not_ge hp),mul_one]
      exact hψM.trans (le_max_left _ _)
  have hb := mul_le_mul_of_nonneg_left (hmean _ hs.1) (show 0 ≤ max M 1 by positivity)
  have hψx : Psi (primitiveSaddleX g n) ≤ max M 1*K*primitiveSaddleX g n := by nlinarith
  apply (div_le_iff₀ hs.1.1).mpr
  nlinarith [mul_le_mul_of_nonneg_left hψx (show 0 ≤ 2*(g:ℝ) by positivity)]

lemma constant_power_absorption (A R : ℝ) (hA : 0 < A) (hR : 0 < R)
    (r : ℕ) (hr : 1 ≤ r) : A*R^r ≤ (max A 1*max R 1)^r := by
  have hAb : A ≤ (max A 1)^r := (le_max_left _ _).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ (le_max_right A 1) hr)
  have hRb : R^r ≤ (max R 1)^r := pow_le_pow_left₀ hR.le (le_max_left _ _) r
  simpa only [mul_pow] using mul_le_mul hAb hRb (pow_pos hR _).le (by positivity)

end PositiveGenus
open Set Filter WP.Analysis WP.RandomGeometry WP.TightSeparating

/-- Complete ORIGINAL compact-density positive-genus allocation head. -/
theorem super_positive_genus_allocation_proved (P : PsiTheory) :
    ∀ M : ℝ, 0 < M → ∃ C c v₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < v₀ ∧
      ∃ g₀ n₀ : ℕ, ∀ g n : ℕ, g₀ ≤ g → n₀ ≤ n → (n : ℝ) ≤ M * (g : ℝ) →
      ∀ i j r : ℕ, 1 ≤ i → 1 ≤ j → 1 ≤ r → i + j + r = g + 1 →
      complexity i r ≤ complexity j r → ∀ v ∈ Icc (0 : ℝ) v₀,
      Real.exp (v * (complexity i r : ℝ)) * tiltedGenusAllocation P g n i j r v ≤
        C ^ r / (g : ℝ) * Real.exp (-c * (complexity i r : ℝ)) /
          Real.sqrt (complexity i r : ℝ) := by
  obtain ⟨K,T,hK,hT,htransfer⟩ := PositiveGenus.tilted_coefficient_transfer P
  obtain ⟨A,hA,hmarked⟩ := PositiveGenus.actual_marked_pair_bound P
  intro M hM
  obtain ⟨b,hb,hsaddle⟩ := WP.V5.DenseM2.bounded_density_saddle_compact M hM
  obtain ⟨B,D,w,hB,hD,hw,hlog,hlogTilt⟩ := PositiveGenus.compact_endpoint_tilt b hb
  obtain ⟨N,hN,hNx⟩ := PositiveGenus.compact_saddle_n_over_x M hM
  let c : ℝ := Real.log 2/2
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  let L : ℝ := 1+3/2*B
  have hL : 0 < L := by dsimp [L];positivity
  let v₀ : ℝ := min w (c/L)
  have hv₀ : 0 < v₀ := lt_min hw (div_pos hc hL)
  let Q : ℝ := 8*K*A*N
  have hQ : 0 < Q := by dsimp [Q];positivity
  let R : ℝ := Real.exp (Real.log 4+2*D)/physicalP
  have hP : 0 < physicalP := by change 0 < 2*Real.pi^2;positivity
  have hR : 0 < R := div_pos (Real.exp_pos _) hP
  let C : ℝ := max Q 1*max R 1
  have hC : 0 < C := by dsimp [C];positivity
  refine ⟨C,c,v₀,hC,hc,hv₀,max 17 (Nat.ceil T+2),Nat.ceil T+2,?_⟩
  intro g n hg hn hng i j r hi hj hr he hord v hv
  have hg17 : 17 ≤ g := (le_max_left _ _).trans hg
  have hg2 : 2 ≤ g := by omega
  have hn2 : 2 ≤ n := by omega
  have hgR : 0 < (g:ℝ) := by exact_mod_cast (show 0<g by omega)
  have hs := WP.V5.Stage1.ShortFS3.source_saddle_spec g n hg2 hn2
  let x : ℝ := primitiveSaddleX g n
  have hx : x ∈ Ioo (0:ℝ) xCritical := hs.1
  have hxp : 0 < x := hx.1
  have hxb : x ≤ b := (hsaddle g n hg2 (by omega) hng).2
  have ht := hlogTilt x ⟨hx.1,hxb⟩ v ⟨hv.1,hv.2.trans (min_le_left _ _)⟩
  have hsize : T ≤ min (complexity g 1:ℝ) ((n-1:ℕ):ℝ) := by
    have hceil : T ≤ (Nat.ceil T:ℝ) := Nat.le_ceil T
    have hgNat : Nat.ceil T+2 ≤ g := (le_max_right _ _).trans hg
    have hgCast : (Nat.ceil T:ℝ)+2 ≤ (g:ℝ) := by exact_mod_cast hgNat
    have hnNat : Nat.ceil T ≤ n-1 := by omega
    have hnCast : (Nat.ceil T:ℝ) ≤ (n-1:ℕ) := by exact_mod_cast hnNat
    refine le_min ?_ (hceil.trans hnCast)
    rw [primitive_complexity g (by omega)]
    linarith
  have hsad : (2*(g:ℝ)-1)*Psi x=(n:ℝ)-1 := by
    simpa only [primitive_complexity g (by omega),Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] using hs.2
  have hcoef := htransfer g n i j r hg17 hn2 hi hj hr he hord hsize x hx hsad v ht.1
  have hfi : 0 < markedF P i r (x*Real.exp v) := WP.V5.Stage1.GraphCoefficient.marked_real_positive P i r hr _ ht.1
  have hfj : 0 < markedF P j r x := WP.V5.Stage1.GraphCoefficient.marked_real_positive P j r hr _ hx
  have hfg : 0 < markedF P g 1 x := WP.V5.Stage1.GraphCoefficient.marked_real_positive P g 1 (by norm_num) x hx
  have hpair := hmarked g i j r hi hj hr he B D x v hB.le hD.le hv.1 hx ht.1
    (hlog x ⟨hx.1.le,hxb⟩) ht.2.1 ht.2.2
  have hsum : complexity i r+complexity j r=2*g-2 := by unfold complexity;omega
  have hai : 1 ≤ complexity i r := by unfold complexity;omega
  have hΓ := PositiveGenus.gamma_weight_pair_decay g (complexity i r) (complexity j r) hg2 hai hord hsum
  have hcut : L*v ≤ c := by
    have h := hv.2.trans (min_le_right _ _)
    exact (by simpa only [mul_comm] using (le_div_iff₀ hL).mp h)
  have hnOver : (n:ℝ)/x ≤ N*(g:ℝ) := hNx g n hg2 hn2 hng
  have haR : 0 < (complexity i r:ℝ) := by exact_mod_cast (show 0<complexity i r by omega)
  have hsqrt : 0 < Real.sqrt (complexity i r:ℝ) := Real.sqrt_pos.mpr haR
  have hraw : Real.exp (v*(complexity i r:ℝ))*tiltedGenusAllocation P g n i j r v ≤
      Q*R^r/(g:ℝ)*Real.exp (-c*(complexity i r:ℝ))/Real.sqrt (complexity i r:ℝ) := by
    rw [PositiveGenus.actual_allocation_coefficient P g n i j r (by omega) hi hj hr he v]
    have hfirst := mul_le_mul_of_nonneg_left hcoef
      (mul_nonneg (Real.exp_pos (v*(complexity i r:ℝ))).le
        (div_pos (by positivity : (0:ℝ)<n) (pow_pos hP r)).le)
    have hdecay : Real.exp (L*v*(complexity i r:ℝ))*Real.exp (-Real.log 2*(complexity i r:ℝ)) ≤
        Real.exp (-c*(complexity i r:ℝ)) := by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hcEq : Real.log 2=2*c := by dsimp [c];ring
      nlinarith [mul_le_mul_of_nonneg_right hcut haR.le]
    calc
      _ ≤ ((n:ℝ)/x)*(K/physicalP^r)*
          (Real.exp (v*(complexity i r:ℝ))*(markedF P i r (x*Real.exp v)*markedF P j r x/markedF P g 1 x)) := by
            convert hfirst using 1 <;> ring
      _ ≤ ((n:ℝ)/x)*(K/physicalP^r)*
          (A*Real.exp ((Real.log 4+2*D)*(r:ℝ))*Real.exp (L*v*(complexity i r:ℝ))*
            (gammaWeight (complexity i r)*gammaWeight (complexity j r)/gammaWeight (2*g-1))) := by
            exact mul_le_mul_of_nonneg_left hpair (by positivity)
      _ ≤ ((n:ℝ)/x)*(K/physicalP^r)*
          (A*Real.exp ((Real.log 4+2*D)*(r:ℝ))*Real.exp (L*v*(complexity i r:ℝ))*
            (8*Real.exp (-Real.log 2*(complexity i r:ℝ))/((g:ℝ)^2*Real.sqrt (complexity i r:ℝ)))) := by
            gcongr
      _ = ((n:ℝ)/x)*(8*K*A)*(Real.exp (Real.log 4+2*D)/physicalP)^r*
          (Real.exp (L*v*(complexity i r:ℝ))*Real.exp (-Real.log 2*(complexity i r:ℝ)))/
            ((g:ℝ)^2*Real.sqrt (complexity i r:ℝ)) := by
              rw [div_pow,show Real.exp ((Real.log 4+2*D)*(r:ℝ))=
                (Real.exp (Real.log 4+2*D))^r by rw [mul_comm,Real.exp_nat_mul]]
              ring
      _ ≤ (N*(g:ℝ))*(8*K*A)*R^r*Real.exp (-c*(complexity i r:ℝ))/
          ((g:ℝ)^2*Real.sqrt (complexity i r:ℝ)) := by
            have hscale := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnOver (show 0 ≤ 8*K*A by positivity))
              (pow_pos hR r).le
            exact div_le_div_of_nonneg_right (mul_le_mul hscale hdecay
              (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (by positivity)) (by positivity)

      _ = _ := by dsimp only [Q,R];field_simp
  have hpower : Q*R^r ≤ C^r := PositiveGenus.constant_power_absorption Q R hQ hR r hr
  exact hraw.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpower hgR.le) (Real.exp_pos _).le) hsqrt.le)

end WP.V5.DenseGeometry
