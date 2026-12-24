import Papers.WP.Proof.Spectral.Dense.CuspPenalty.NoComplementSaddle
import Papers.WP.Proof.Statements.V5.DenseGeometry.CuspPenalty.NoComplement

/-! Summing the actual ordered zero-boundary WP factors, with the original
length bounds, in the no-positive-complement sector of (R.16). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe u v

namespace WP.V5.DenseGeometry
open WP WP.External WP.RandomGeometry
open Set Filter
open scoped BigOperators Classical _root_.Topology

/-- The exact upper bound for the physical length simplex in (R.7). -/
def penaltyLengthFactor (r d : ℕ) (u : ℝ) : ℝ :=
  let L := 4*Real.pi*u*(d:ℝ)
  Real.exp L*L^(2*r)/((2*r).factorial:ℝ)

theorem penaltyLengthFactor_upper :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ g r d : ℕ, d ≤ 2*g+r → ∀ u ∈ Icc (0:ℝ) 1,
      penaltyLengthFactor r d u ≤ D^(g+r)*(u^2)^r := by
  let a := 4*Real.pi
  let b := a+1
  have ha : 1 ≤ a := by dsimp [a]; nlinarith [Real.pi_gt_three]
  have hb : 0 ≤ b := by dsimp [b]; linarith
  let D := a^2*Real.exp (2*b)
  have hD : 1 ≤ D :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (Real.one_le_exp (by positivity))
  refine ⟨D,hD,?_⟩
  intro g r d hd u hu
  have hL : a*u*(d:ℝ) ≤ a*(d:ℝ) := by
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (zero_le_one.trans ha) hu.2) (by positivity)
  have hD₁ : Real.exp b*(a^2) ≤ D := by
    dsimp only [D]
    rw [mul_comm]
    gcongr
    linarith
  have hD₂ : Real.exp (2*b) ≤ D := le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ ha)
  have hd' : (d:ℝ) ≤ 2*(g:ℝ)+r := by exact_mod_cast hd
  change Real.exp (a*u*(d:ℝ))*(a*u*(d:ℝ))^(2*r)/((2*r).factorial:ℝ) ≤ _
  calc
    _ = Real.exp (a*u*(d:ℝ))*((a*u)^2)^r*
          ((d:ℝ)^(2*r)/((2*r).factorial:ℝ)) := by rw [mul_pow,pow_mul]; ring
    _ ≤ Real.exp (a*(d:ℝ))*((a*u)^2)^r*Real.exp (d:ℝ) := by
      have hh := Real.pow_div_factorial_le_exp (d:ℝ) (Nat.cast_nonneg d) (2*r)
      gcongr
    _ = Real.exp (b*(d:ℝ))*(a^2)^r*(u^2)^r := by
      rw [mul_pow,mul_pow,show b*(d:ℝ)=a*(d:ℝ)+d by dsimp [b]; ring,Real.exp_add]
      ring
    _ ≤ Real.exp (b*(2*(g:ℝ)+r))*(a^2)^r*(u^2)^r := by gcongr
    _ = Real.exp (2*b)^g*(Real.exp b*a^2)^r*(u^2)^r := by
      rw [show b*(2*(g:ℝ)+r)= (g:ℝ)*(2*b)+(r:ℝ)*b by ring,Real.exp_add,
        Real.exp_nat_mul,Real.exp_nat_mul,mul_pow]
      ring
    _ ≤ _ := by rw [pow_add]; gcongr

private lemma finite_geometric_bound (q : ℝ) (hq : q ∈ Icc (0:ℝ) (1/2)) (L : ℕ) :
    ∑ l ∈ Finset.range L, q^l ≤ 2 := by
  have hq₁ : q < 1 := hq.2.trans_lt (by norm_num)
  have hs := summable_geometric_of_lt_one hq.1 hq₁
  calc
    _ ≤ ∑' l:ℕ, q^l := hs.sum_le_tsum _ (fun _ _ => pow_nonneg hq.1 _)
    _ = (1-q)⁻¹ := tsum_geometric_of_lt_one hq.1 hq₁
    _ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (sub_pos.mpr hq₁)]
      linarith [hq.2]

private lemma no_complement_geometric_sum (q : ℝ) (hq : q ∈ Icc (0:ℝ) (1/2)) (g L : ℕ) :
    (∑ l ∈ Finset.range (L+1), ∑ v ∈ Finset.range (g+1),
      if 0 < l+2*v then q^(l+2*v) else 0) ≤ 6*q := by
  have h₁ : q ≤ 1 := hq.2.trans (by norm_num)
  have htail : (∑ v ∈ Finset.range g, q^(v+1)) ≤ 2*q := by
    simp_rw [pow_succ]
    rw [←Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (finite_geometric_bound q hq g) hq.1
  have hz : (∑ v ∈ Finset.range (g+1), if 0 < 0+2*v then q^(0+2*v) else 0) ≤ 2*q := by
    rw [Finset.sum_range_succ']
    simp only [Nat.mul_zero,add_zero,lt_self_iff_false,ite_false,zero_add]
    refine (Finset.sum_le_sum (s := Finset.range g) (fun v _ => ?_)).trans htail
    rw [ite_eq_left (show 0<2*(v+1) by omega)]
    exact pow_le_pow_of_le_one hq.1 h₁ (by omega)
  have hpos (l : ℕ) : (∑ v ∈ Finset.range (g+1), if 0 < (l+1)+2*v then q^((l+1)+2*v) else 0) ≤
      2*q^(l+1) := by
    have hif (v : ℕ) : (if 0 < (l+1)+2*v then q^((l+1)+2*v) else 0) = q^((l+1)+2*v) :=
      ite_eq_left (by omega)
    simp_rw [hif,pow_add]
    rw [←Finset.mul_sum,mul_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg hq.1 _))
    refine (Finset.sum_le_sum (fun v _ => ?_)).trans (finite_geometric_bound q hq _)
    exact pow_le_pow_of_le_one hq.1 h₁ (by omega)
  rw [Finset.sum_range_succ']
  calc
    _ ≤ (∑ l ∈ Finset.range L, 2*q^(l+1)) + 2*q := add_le_add (Finset.sum_le_sum (fun l _ => hpos l)) hz
    _ ≤ 6*q := by
      simp_rw [pow_succ]
      rw [←Finset.mul_sum,←Finset.sum_mul]
      have hh := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (finite_geometric_bound q hq L) hq.1) (by norm_num : (0:ℝ) ≤ 2)
      linarith

/-- The full original ordered (R.5) contribution for the (R.16) sector,
including the physical length integrals and all allowed l and v, is
uniformly bounded by (C u^2/sqrt n). The upper cut L may be arbitrary. -/
theorem actual_ordered_no_complement_weighted_sum {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P) :
    ∃ C K u₀ : ℝ, 0 < C ∧ 0 < K ∧ 0 < u₀ ∧ ∃ g₀ : ℕ,
      ∀ g n L : ℕ, g₀ ≤ g → K*(g:ℝ) ≤ n → ∀ u ∈ Icc (0:ℝ) u₀, ∀ θ ∈ Icc (0:ℝ) 1,
      (∑ l ∈ Finset.range (L+1), ∑ v ∈ Finset.range (g+1),
        if 0 < l+2*v then
          penaltyLengthFactor (l+2*v) (2*g-2+l) u *
            actualOrderedPenaltyZeroVolumeFactor P G g n (g-v) l v 0 Fin.elim0 Fin.elim0 θ
        else 0) ≤ C*u^2/Real.sqrt (n:ℝ) := by
  obtain ⟨A,B,x₀,hA,hB,hx₀,hx₀c,hS⟩ := no_positive_complement_saddle_bound P
  obtain ⟨D,hD,hL⟩ := penaltyLengthFactor_upper
  obtain ⟨K,hK,hSaddle⟩ := GenusBridge.saddle_above x₀ hx₀ hx₀c
  obtain ⟨E,K',hE,hK',g₁,hEval⟩ := cusp_penalty_evaluation_proved P
  let Z := B*D
  have hZ : 1 ≤ Z := one_le_mul_of_one_le_of_one_le hB hD
  have hZ₀ : 0 < Z := zero_lt_one.trans_le hZ
  obtain ⟨F,K'',hF,hK'',g₂,hR⟩ := cusp_penalty_no_positive_complement_scalar_proved Z hZ₀
  let u₀ := min 1 (Real.sqrt ((2*Z)⁻¹))
  have hu₀ : 0 < u₀ := lt_min zero_lt_one (Real.sqrt_pos.mpr (by positivity))
  refine ⟨(6*Z*E*A)*F,max K (max K' K''),u₀,by positivity,
    hK.trans_le (le_max_left _ _),hu₀,max 2 (max g₁ g₂),?_⟩
  intro g n L hg hn u hu θ hθ
  have hg₀ : 2 ≤ g := (le_max_left _ _).trans hg
  have hg₁ : g₁ ≤ g := (le_max_left _ _).trans ((le_max_right _ _).trans hg)
  have hg₂ : g₂ ≤ g := (le_max_right _ _).trans ((le_max_right _ _).trans hg)
  have hgR : 0 ≤ (g:ℝ) := Nat.cast_nonneg _
  have hKn : K*(g:ℝ) ≤ n := (mul_le_mul_of_nonneg_right (le_max_left _ _) hgR).trans hn
  have hK'n : K'*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hgR).trans hn
  have hK''n : K''*(g:ℝ) ≤ n :=
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hgR).trans hn
  obtain ⟨hn₂,hx⟩ := hSaddle g n hg₀ hKn
  have hSt : Stable g n := by unfold Stable; omega
  have hU : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,hu.2.trans (min_le_left _ _)⟩
  have huS : u ≤ Real.sqrt ((2*Z)⁻¹) := hu.2.trans (min_le_right _ _)
  let q := Z*u^2
  have hq : q ∈ Icc (0:ℝ) (1/2) := by
    refine ⟨by dsimp only [q]; positivity,?_⟩
    have hsq := pow_le_pow_left₀ hu.1 huS 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    refine (mul_le_mul_of_nonneg_left hsq hZ₀.le).trans_eq ?_
    field_simp
  let N := (n:ℝ)*parentSigma g n*Z^g*Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(g:ℝ)-3/2)
  have hN : 0 ≤ N := by
    have hε : 0 ≤ denseEpsilon g n :=
      sub_nonneg.mpr ((div_le_one Analysis.xCritical_pos_parameter).mpr hx.2.le)
    exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
      (pow_nonneg hZ₀.le _)) (Real.rpow_nonneg hε _)
  have hsum := no_complement_geometric_sum q hq g L
  have hterm (l v : ℕ) (hv : v ≤ g) (hr : 0 < l+2*v) :
      penaltyLengthFactor (l+2*v) (2*g-2+l) u *
          actualOrderedPenaltyZeroVolumeFactor P G g n (g-v) l v 0 Fin.elim0 Fin.elim0 θ
        ≤ E*A*N*q^(l+2*v) := by
    let r := l+2*v
    let h := g-v
    have hgv : g=h+v := by dsimp [h]; omega
    have hd : 1 ≤ complexity h r := by unfold complexity h r; omega
    have hEul : g+l+v+0=h+(∑ i : Fin 0, (Fin.elim0 i:ℕ))+(l+2*v+∑ i : Fin 0, (Fin.elim0 i:ℕ)) := by
      simp only [Finset.univ_eq_empty,Finset.sum_empty,add_zero]
      omega
    have hr' : 1 ≤ l+2*v+∑ i : Fin 0, (Fin.elim0 i:ℕ) := by
      simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using
        (show 1 ≤ l+2*v by omega)
    have hd' : 1 ≤ complexity h (l+2*v+∑ i : Fin 0, (Fin.elim0 i:ℕ)) := by
      simpa only [Finset.univ_eq_empty,Finset.sum_empty,add_zero] using hd
    have hs := hS g n h l v hg₀ hgv hr hx θ hθ
    have hvol : actualOrderedPenaltyZeroVolumeFactor P G g n h l v 0 Fin.elim0 Fin.elim0 θ ≤
        E*(A*(n:ℝ)*parentSigma g n*B^(g+r)*
          Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(g:ℝ)-3/2)) := by
      rw [actual_ordered_penalty_zero_volume_factor_eq P G g n h l v 0 Fin.elim0 Fin.elim0 θ
        (by omega) hSt hr' (fun i => i.elim0) hEul]
      exact (hEval g n hg₁ hK'n h l v 0 Fin.elim0 Fin.elim0 (fun i => i.elim0)
        hd' hr' hEul θ hθ).trans (mul_le_mul_of_nonneg_left hs hE.le)
    have hε : 0 ≤ denseEpsilon g n :=
      sub_nonneg.mpr ((div_le_one Analysis.xCritical_pos_parameter).mpr hx.2.le)
    have hl := hL g r (2*g-2+l) (by dsimp [r]; omega) u hU
    have hu' : 0 ≤ u := hu.1
    have hB₀ : 0 ≤ B := zero_le_one.trans hB
    have hεpow : 0 ≤ Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(g:ℝ)-3/2) := Real.rpow_nonneg hε _
    change penaltyLengthFactor r (2*g-2+l) u *
          actualOrderedPenaltyZeroVolumeFactor P G g n h l v 0 Fin.elim0 Fin.elim0 θ ≤ _
    calc
      _ ≤ penaltyLengthFactor r (2*g-2+l) u *
          (E*(A*(n:ℝ)*parentSigma g n*B^(g+r)*Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(g:ℝ)-3/2))) :=
        mul_le_mul_of_nonneg_left hvol (by unfold penaltyLengthFactor; positivity)
      _ ≤ (D^(g+r)*(u^2)^r)*
          (E*(A*(n:ℝ)*parentSigma g n*B^(g+r)*Real.rpow (denseEpsilon g n) ((5/2:ℝ)*(g:ℝ)-3/2))) := by
        exact mul_le_mul_of_nonneg_right hl (by unfold parentSigma; positivity)
      _ = _ := by dsimp only [N,q,Z]; rw [pow_add,mul_pow,mul_pow]; ring
  calc
    _ ≤ E*A*N*(∑ l ∈ Finset.range (L+1), ∑ v ∈ Finset.range (g+1),
         if 0 < l+2*v then q^(l+2*v) else 0) := by
      simp_rw [Finset.mul_sum,mul_ite,mul_zero]
      apply Finset.sum_le_sum
      intro l _
      apply Finset.sum_le_sum
      intro v hv
      split_ifs with h
      · exact hterm l v (by have hh := Finset.mem_range.mp hv; omega) h
      · exact le_rfl
    _ ≤ E*A*N*(6*q) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (6*Z*E*A)*(N*u^2) := by dsimp only [q]; ring
    _ ≤ _ := by
      have h := hR g n hg₂ hK''n u hu.1
      change N*u^2 ≤ F*u^2/Real.sqrt (n:ℝ) at h
      exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6*Z*E*A)).trans_eq (by ring)

end WP.V5.DenseGeometry
