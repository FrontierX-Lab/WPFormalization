import Papers.WP.Proof.Spectral.Dense.CuspPenalty.PositiveComplementVolume
import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NoComplementWeighted

/-! Sum the complete positive-complement topology weights at ranks
r≥3. The original two small scales are kept separate in the genus and
rank sums. -/
noncomputable section
set_option autoImplicit false
open Set
open scoped BigOperators Classical

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry

private theorem succ_le_two_pow (r : ℕ) : r+1 ≤ 2^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    rw [pow_succ]
    omega

private theorem geometric_range_half (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) (N : ℕ) :
    (∑ i ∈ Finset.range N, x^i) ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ',pow_zero]
    simp_rw [pow_succ',←Finset.mul_sum]
    have hh := mul_le_mul_of_nonneg_left ih hx.1
    linarith [hx.2]

private theorem geometric_rank_tail (x : ℝ) (hx : x ∈ Icc (0:ℝ) (1/2)) (R : ℕ) :
    (∑ r ∈ Finset.Icc 3 R, x^r) ≤ 2*x^3 := by
  calc
    _ ≤ ∑ j ∈ Finset.range (R+1), x^3*x^j := by
      apply Finset.sum_le_sum_of_injOn (fun i : ℕ => i-3)
      · intro i hi j hj he
        have hi₁ := (Finset.mem_Icc.mp hi).1
        have hj₁ := (Finset.mem_Icc.mp hj).1
        change i-3=j-3 at he
        omega
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        have hi₁ := (Finset.mem_Icc.mp hi).2
        exact Finset.mem_range.mpr (by omega)
      · intro i hi
        rw [←pow_add]
        have hi₁ := (Finset.mem_Icc.mp hi).1
        rw [Nat.add_sub_of_le hi₁]
      · intro _ _ _
        exact mul_nonneg (pow_nonneg hx.1 _) (pow_nonneg hx.1 _)
    _ ≤ _ := by
      rw [←Finset.mul_sum,mul_comm 2]
      exact mul_le_mul_of_nonneg_left (geometric_range_half x hx _) (pow_nonneg hx.1 _)

universe u v
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}

def largeBoundaryWeight (G : WeilPeterssonGeometry.{u,v} P)
    (g n r h l v₀ w : ℕ) (u θ : ℝ) : ℝ :=
  if 1 ≤ complexity h r then
    penaltyLengthFactor r (complexity h r) u * orderedPenaltySectorVolume G g n r h l v₀ w θ
  else 0

/-- The entire actual ordered positive-complement scalar sector at ranks
at least three. The estimates are uniform in the two finite exterior
summation cutoffs. -/
theorem actual_large_boundary_weighted_sum (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 1 ≤ K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n R H : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1),
        ∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
          largeBoundaryWeight G g n r h l v₀ w u θ) ≤ C*(n:ℝ)*parentSigma g n*u^6 := by
  obtain ⟨B,K₁,hB,hK₁,g₁,hVol⟩ := actual_positive_complement_genus_volume_upper G
  obtain ⟨D,hD,hLen⟩ := penaltyLengthFactor_upper
  let A := 16*B*D
  have hB₀ := zero_le_one.trans hB
  have hD₀ := zero_le_one.trans hD
  have hA : 0 < A := by dsimp only [A]; positivity
  have hA₁ : B*D ≤ A := by
    dsimp only [A]
    nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hD)]
  obtain ⟨K₂,hK₂,hWindow⟩ := ExceptionalBridge.uniform_master (1/(2*A)) (by positivity)
  let u₀ := min 1 (Real.sqrt (1/(2*A)))
  have hu₀ : 0 < u₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  refine ⟨4*B*A^3,max 1 (max K₁ K₂),u₀,by positivity,le_max_left _ _,hu₀,max 3 g₁,?_⟩
  intro g n R H hg hn u hu θ hθ
  have hg₃ : 3 ≤ g := (le_max_left _ _).trans hg
  have hg₁ : g₁ ≤ g := (le_max_right _ _).trans hg
  have hgK₁ : K₁*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)).trans hn
  have hgK₂ : K₂*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (Nat.cast_nonneg _)).trans hn
  obtain ⟨hn₂,hε,hε₁,hεA,_⟩ := hWindow g n (by omega) hgK₂
  have hst : Stable g n := by unfold Stable;omega
  have hU : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have huZ : 0 ≤ u := hu.1
  have hεpow : 0 ≤ Real.rpow (denseEpsilon g n) (5/2:ℝ) := Real.rpow_nonneg hε.le _
  let X := A*u^2
  let Y := A*Real.rpow (denseEpsilon g n) (5/2:ℝ)
  let N := B*(n:ℝ)*parentSigma g n
  have hN : 0 ≤ N := mul_nonneg (mul_nonneg (zero_le_one.trans hB) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  have hX : X ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨mul_nonneg hA.le (sq_nonneg _),?_⟩
    have hu' : u ≤ Real.sqrt (1/(2*A)) := hu.2.trans (min_le_right _ _)
    have hs := pow_le_pow_left₀ hu.1 hu' 2
    rw [Real.sq_sqrt (by positivity)] at hs
    exact (mul_le_mul_of_nonneg_left hs hA.le).trans_eq (by field_simp)
  have hY : Y ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨mul_nonneg hA.le (Real.rpow_nonneg hε.le _),?_⟩
    have hs : Real.rpow (denseEpsilon g n) (5/2:ℝ) ≤ denseEpsilon g n := by
      change (denseEpsilon g n)^(5/2:ℝ) ≤ _
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hε hε₁
        (by norm_num : (1:ℝ) ≤ 5/2)
    exact (mul_le_mul_of_nonneg_left (hs.trans hεA) hA.le).trans_eq (by field_simp)
  have hterm (r h l v₀ w : ℕ) (hw : 1 ≤ w) :
      largeBoundaryWeight G g n r h l v₀ w u θ ≤
        (2^r:ℝ) * N * ((B*D)^(r+h)) * (u^2)^r *
          (Real.rpow (denseEpsilon g n) (5/2:ℝ))^h := by
    unfold largeBoundaryWeight
    split_ifs with hd
    · rw [ordered_penalty_sector_sum_degree_genus]
      have hn' : 1 ≤ n := by omega
      let M := N*B^(r+h)*Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(h:ℝ))
      have hM : 0 ≤ M := by
        dsimp [M]
        exact mul_nonneg (mul_nonneg hN (pow_nonneg (zero_le_one.trans hB) _))
          (Real.rpow_nonneg hε.le _)
      have hs : (∑ p ∈ positiveComplementDegrees l v₀ w r,
          orderedPenaltyDegreeGenusVolume G g n h l v₀ w (fun j => (p j).val) θ) ≤ (2^r:ℝ)*M := by
        calc
          _ ≤ ∑ _p ∈ positiveComplementDegrees l v₀ w r, M := by
            apply Finset.sum_le_sum
            intro p hp
            obtain ⟨hp₁,hrEq⟩ := (Finset.mem_filter.mp hp).2
            have hd' : 1 ≤ complexity h (l+2*v₀+∑ j,(p j).val) := by
              rw [hrEq]
              exact hd
            have hstep := hVol g n hg₁ hgK₁ hst hn' h l v₀ w hw (fun j => (p j).val)
              hp₁ hd' θ hθ
            rw [hrEq] at hstep
            have hpSum : 1 ≤ ∑ j,(p j).val := by
              let j : Fin w := ⟨0,by omega⟩
              exact (hp₁ j).trans (Finset.single_le_sum (f:=fun i => (p i).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
            have hpSum' : (1:ℝ) ≤ ((∑ j,(p j).val : ℕ):ℝ) := by exact_mod_cast hpSum
            have hExtra : (5/2:ℝ)*(h:ℝ) ≤
                (5/2:ℝ)*((h:ℝ)+(v₀:ℝ))+(3/2:ℝ)*(((∑ j,(p j).val:ℕ):ℝ)-1) := by
              linarith [Nat.cast_nonneg (α:=ℝ) v₀]
            exact hstep.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hε hε₁ hExtra)
              (mul_nonneg hN (pow_nonneg (zero_le_one.trans hB) _)))
          _ ≤ _ := by
            rw [Finset.sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast positive_complement_degrees_card l v₀ w r) hM
      have hDδ : complexity h r ≤ 2*h+r := by unfold complexity; omega
      have hsLen := hLen h r (complexity h r) hDδ u hU
      refine (mul_le_mul_of_nonneg_left hs (by unfold penaltyLengthFactor; positivity)).trans ?_
      refine (mul_le_mul_of_nonneg_right hsLen (mul_nonneg (by positivity) hM)).trans_eq ?_
      dsimp only [M]
      have hPow : Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(h:ℝ)) =
          (Real.rpow (denseEpsilon g n) (5/2:ℝ))^h := Real.rpow_mul_natCast hε.le _ _
      rw [mul_pow,hPow,show h+r=r+h by omega]
      ring
    · exact by
        positivity
  have hblock (r h : ℕ) :
      (∑ l ∈ Finset.range (r+1), ∑ v₀ ∈ Finset.range (r+1), ∑ w ∈ Finset.Icc 1 r,
        largeBoundaryWeight G g n r h l v₀ w u θ) ≤ N*X^r*Y^h := by
    let Q := (2^r:ℝ) * N * (B*D)^(r+h) * (u^2)^r *
      (Real.rpow (denseEpsilon g n) (5/2:ℝ))^h
    have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
    have hwcard : (Finset.Icc (1:ℕ) r).card ≤ r+1 := by
      have hsub : Finset.Icc (1:ℕ) r ⊆ Finset.range (r+1) :=
        fun i hi => Finset.mem_range.mpr (by have hi₂ := (Finset.mem_Icc.mp hi).2;omega)
      simpa only [Finset.card_range] using Finset.card_le_card hsub
    have hcard : ((r+1:ℕ):ℝ) ≤ (2:ℝ)^r := by exact_mod_cast succ_le_two_pow r
    calc
      _ ≤ ∑ _l ∈ Finset.range (r+1), ∑ _v ∈ Finset.range (r+1), ∑ _w ∈ Finset.Icc 1 r, Q := by
        apply Finset.sum_le_sum
        intro l _
        apply Finset.sum_le_sum
        intro v₀ _
        apply Finset.sum_le_sum
        intro w hw
        exact hterm r h l v₀ w (Finset.mem_Icc.mp hw).1
      _ ≤ ((r+1:ℕ):ℝ)^3 * Q := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have hw : ((Finset.Icc (1:ℕ) r).card:ℝ) ≤ ((r+1:ℕ):ℝ) := by exact_mod_cast hwcard
        have Hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hQ)
          (show 0 ≤ ((r+1:ℕ):ℝ)*((r+1:ℕ):ℝ) by positivity)
        convert Hh using 1 <;> ring
      _ ≤ ((2:ℝ)^r)^3 * Q :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 3) hQ
      _ = N*X^r*((B*D)*Real.rpow (denseEpsilon g n) (5/2:ℝ))^h := by
        have h16 : ((2:ℝ)^r)^3*2^r = (16:ℝ)^r := by
          rw [←pow_succ,←pow_mul,Nat.mul_comm r 4,pow_mul]
          norm_num
        have hXr : X^r = (16:ℝ)^r*(B*D)^r*(u^2)^r := by
          dsimp only [X,A]
          rw [show 16*B*D*u^2 = (16*(B*D))*u^2 by ring,mul_pow,mul_pow]
        calc
          _ = (((2:ℝ)^r)^3*2^r)*N*((B*D)^r*(u^2)^r)*
              ((B*D)*Real.rpow (denseEpsilon g n) (5/2:ℝ))^h := by
            dsimp only [Q]
            rw [pow_add,mul_pow (B*D) (Real.rpow (denseEpsilon g n) (5/2:ℝ))]
            ring
          _ = _ := by rw [h16,hXr]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hN (pow_nonneg hX.1 _))
        apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) (by positivity))
          (Real.rpow_nonneg hε.le _))
        exact mul_le_mul_of_nonneg_right hA₁ (Real.rpow_nonneg hε.le _)
  calc
    _ ≤ ∑ r ∈ Finset.Icc 3 R, ∑ h ∈ Finset.range (H+1), N*X^r*Y^h := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.sum_le_sum (fun h _ => hblock r h)
    _ ≤ ∑ r ∈ Finset.Icc 3 R, (2*N)*X^r := by
      apply Finset.sum_le_sum
      intro r _
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (geometric_range_half Y hY _) (mul_nonneg hN (pow_nonneg hX.1 _))).trans_eq (by ring)
    _ ≤ (2*N)*(2*X^3) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (geometric_rank_tail X hX _) (by positivity)
    _ = _ := by dsimp only [N,X]; ring

end WP.V5.DenseGeometry
