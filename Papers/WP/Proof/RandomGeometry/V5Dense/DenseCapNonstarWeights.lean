import Papers.WP.Proof.RandomGeometry.V5Dense.ActualMomentCriticalBounds
import Papers.WP.Proof.Coefficients.V5SublinearStableEnvelope.UnstableFactors

/-! The positive local series in the rooted cap-tree estimate of P.1.
A compact lower mark restricts every leaf's own cusp count. The bound for
internal vertices uses the complete planar derivative series. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.DenseAllrCutCode

open Set Filter WP.RandomGeometry WP.V5.DenseGeometry WP.V5.DenseM2
open WP.V5.DensePositiveMoments WP.V5.DenseCapCount WP.V5.DenseShifts
open scoped Topology

/-- The weight of a genus-zero vertex with `c` children, its one parent
boundary, and `j` assigned cusps, at the actual coefficient radius. -/
def planarVertexWeight (P : PsiTheory) (c j : ℕ) (x : ℝ) : ℝ :=
  realCoeff (iteratedDeriv (c+1) (Phi P 0)) j * x^j

theorem planarVertexWeight_eq_volume (P : PsiTheory) (c j : ℕ) (x : ℝ) :
    planarVertexWeight P c j x =
      volumeModel P 0 (j + (c+1)) /
        (physicalP ^ dimension 0 (j + (c+1)) * (j.factorial : ℝ)) * x^j := by
  rw [planarVertexWeight, marked_realCoeff_volume]
  rfl

theorem planarVertexWeight_nonneg (P : PsiTheory) (c j : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ planarVertexWeight P c j x := by
  rw [planarVertexWeight_eq_volume]
  exact mul_nonneg (div_nonneg (volumeModel_nonneg_nonempty P 0 _ (by omega)) (by
    unfold physicalP; positivity)) (pow_nonneg hx _)

theorem planarVertexWeight_hasSum (P : PsiTheory) (c : ℕ) (x : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    HasSum (fun j => planarVertexWeight P c j x) (markedF P 0 (c+1) x) :=
  planar_marked_hasSum P (c+1) x hx

theorem planarLeafWeight_eq_mark (P : PsiTheory) (j : ℕ) (x : ℝ) :
    planarVertexWeight P 0 j x = x^2 / 2 * generalPlanarTypeWeight P j x := by
  by_cases hj : 2 ≤ j
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i+2 := ⟨j-2, (Nat.sub_add_cancel hj).symm⟩
    have h := general_planar_type_coefficient P (i+2)
    rw [general_planar_type_weight_add_two, one_pow, mul_one] at h
    rw [planarVertexWeight, general_planar_type_weight_add_two, pow_add]
    norm_num only [Nat.zero_add]
    linarith [congrArg (fun z : ℝ => z*x^i*x^2) h]
  · have hj' : j < 2 := by omega
    rw [planarVertexWeight, Nat.zero_add, planar_first_small_zero P j hj',
      generalPlanarTypeWeight, ite_eq_right hj, zero_mul, mul_zero]

/-- Only a leaf weight needs to retain the lower mark cutoff when the
bounded score intervals have been majorized by a common length box. -/
def planarVertexWindowWeight (P : PsiTheory) (c j : ℕ) (x A : ℝ) : ℝ :=
  if c = 0 ∧ ¬ A ≤ (1 - x / xCritical) * ((j : ℝ)-1) then 0
  else planarVertexWeight P c j x

theorem planarVertexWindowWeight_nonneg (P : PsiTheory) (c j : ℕ) (x A : ℝ) (hx : 0 ≤ x) :
    0 ≤ planarVertexWindowWeight P c j x A := by
  unfold planarVertexWindowWeight
  split_ifs
  · exact le_rfl
  · exact planarVertexWeight_nonneg P c j x hx

theorem planarVertexWindowWeight_summable (P : PsiTheory) (c : ℕ) (x A : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) :
    Summable (fun j => planarVertexWindowWeight P c j x A) := by
  apply Summable.of_nonneg_of_le (fun j => planarVertexWindowWeight_nonneg P c j x A hx.1) _
    (planarVertexWeight_hasSum P c x hx).summable
  intro j
  unfold planarVertexWindowWeight
  split_ifs
  · exact planarVertexWeight_nonneg P c j x hx.1
  · exact le_rfl

private theorem leaf_window_sum_bound (P : PsiTheory) (x A : ℝ)
    (hx : x ∈ Ico (0 : ℝ) xCritical) (hA : 0 < A) :
    (∑' j, planarVertexWindowWeight P 0 j x A) ≤
      (xCritical ^ 2 / 2 / A ^ 2) * (1 - x / xCritical) ^ 2 * areaMoment P 2 x := by
  let ε := 1 - x/xCritical
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx.2)
  have hterm (j : ℕ) : planarVertexWindowWeight P 0 j x A ≤
      (xCritical ^ 2 / 2 / A ^ 2) * ε ^ 2 *
        (((j : ℝ)-1)^2 * generalPlanarTypeWeight P j x) := by
    have hweight := general_planar_type_weight_nonneg P j x hx.1
    by_cases hmark : A ≤ ε * ((j : ℝ)-1)
    · have hj : 0 ≤ (j : ℝ)-1 := by
        exact nonneg_of_mul_nonneg_right (hA.le.trans hmark) hε
      have hfac : x^2/2 ≤ (xCritical^2/2/A^2) * ε^2 * ((j : ℝ)-1)^2 := by
        have hsq := pow_le_pow_left₀ hA.le hmark 2
        have hx2 := pow_le_pow_left₀ hx.1 hx.2.le 2
        calc
          _ ≤ xCritical^2/2 := div_le_div_of_nonneg_right hx2 (by norm_num)
          _ ≤ xCritical^2/2 * (ε^2 * ((j : ℝ)-1)^2 / A^2) := by
            apply le_mul_of_one_le_right (by positivity)
            apply (le_div_iff₀ (sq_pos_of_pos hA)).mpr
            simpa only [one_mul, mul_pow] using hsq
          _ = _ := by ring
      have hnot : ¬(0 = 0 ∧ ¬ A ≤ (1-x/xCritical) * ((j : ℝ)-1)) :=
        fun h => h.2 hmark
      rw [planarVertexWindowWeight, ite_eq_right hnot, planarLeafWeight_eq_mark, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac hweight
    · rw [planarVertexWindowWeight, ite_eq_left ⟨rfl,hmark⟩]
      positivity
  have hs : Summable (fun j : ℕ => ((j : ℝ)-1)^2 * generalPlanarTypeWeight P j x) := by
    apply (summable_nat_add_iff 2).mp
    convert momentTwo_summable P x hx using 1
    ext j
    push_cast
    ring
  have hnormalized : (∑' j : ℕ, ((j : ℝ)-1)^2 * generalPlanarTypeWeight P j x) =
      areaMoment P 2 x := by
    rw [← hs.sum_add_tsum_nat_add 2, areaMoment_two_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, general_planar_type_weight_zero,
      general_planar_type_weight_one, mul_zero, zero_add]
    congr 1
    funext j
    push_cast
    ring
  calc
    _ ≤ ∑' j : ℕ, (xCritical ^ 2 / 2 / A ^ 2) * ε ^ 2 *
        (((j : ℝ)-1)^2 * generalPlanarTypeWeight P j x) :=
      (planarVertexWindowWeight_summable P 0 x A hx).tsum_le_tsum hterm
        (hs.mul_left ((xCritical ^ 2 / 2 / A ^ 2) * ε ^ 2))
    _ = _ := by rw [tsum_mul_left, hnormalized]

private theorem branching_weight_bound (P : PsiTheory) (c j : ℕ) (hc : 2 ≤ c)
    (x : ℝ) (hx : 0 < x) :
    planarVertexWeight P c j x ≤
      (2:ℝ)^c / x^(c-2) / 2 * (((j+c : ℕ) : ℝ)-1)^c * generalPlanarTypeWeight P (j+c) x := by
  let k := j+c
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hfac : (k.factorial : ℝ) = (j.factorial : ℝ) * k.descFactorial c := by
    have h := Nat.factorial_mul_descFactorial (show c ≤ k by dsimp [k]; omega)
    have he : k-c=j := by dsimp [k]; omega
    rw [he] at h
    exact_mod_cast h.symm
  have hcoeff : realCoeff (iteratedDeriv (c+1) (Phi P 0)) j =
      (k.descFactorial c : ℝ) * realCoeff (iteratedDeriv 1 (Phi P 0)) k := by
    have hkidx : j+(c+1)=k+1 := by dsimp [k]; omega
    rw [marked_realCoeff_volume, marked_realCoeff_volume, hkidx, hfac]
    have hdes : 0 < (k.descFactorial c : ℝ) := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (show c ≤ k by dsimp [k]; omega))
    field_simp [hdes.ne']
  have he : planarVertexWeight P c j x * x^c =
      (k.descFactorial c : ℝ) * planarVertexWeight P 0 k x := by
    simp only [planarVertexWeight, hcoeff, Nat.zero_add, k, pow_add]
    ring
  have hdesc : (k.descFactorial c : ℝ) ≤ ((2 : ℝ)*((k : ℝ)-1))^c := by
    have hNat := Nat.descFactorial_le_pow k c
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact (show (k.descFactorial c : ℝ) ≤ (k : ℝ)^c by exact_mod_cast hNat).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _)
  have H := mul_le_mul_of_nonneg_right hdesc (planarVertexWeight_nonneg P 0 k x hx.le)
  rw [← he, planarLeafWeight_eq_mark, mul_pow] at H
  have hpow : x^c = x^(c-2)*x^2 := by rw [← pow_add, Nat.sub_add_cancel hc]
  apply le_of_mul_le_mul_right _ (pow_pos hx c)
  calc
    _ ≤ _ := H
    _ = _ := by
      change (2:ℝ)^c * ((k:ℝ)-1)^c * (x^2/2 * generalPlanarTypeWeight P k x) =
        (2:ℝ)^c / x^(c-2) / 2 * ((k:ℝ)-1)^c * generalPlanarTypeWeight P k x * x^c
      rw [hpow]
      field_simp [hx.ne']

private theorem branching_sum_bound (P : PsiTheory) (c : ℕ) (hc : 2 ≤ c) (x : ℝ)
    (hx : x ∈ Ioo (0 : ℝ) xCritical) :
    (∑' j, planarVertexWeight P c j x) ≤ (2:ℝ)^c / x^(c-2) / 2 * areaMoment P c x := by
  let K : ℝ := (2:ℝ)^c / x^(c-2) / 2
  let f : ℕ → ℝ := fun j => Real.rpow ((j:ℝ)+1) (c:ℝ) * generalPlanarTypeWeight P (j+2) x
  let shift : ℕ → ℕ := fun j => j+(c-2)
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hK : 0 ≤ K := by
    dsimp only [K]
    exact div_nonneg (div_nonneg (by positivity) (pow_nonneg hx.1.le _)) (by norm_num)
  have hcomp (j : ℕ) : planarVertexWeight P c j x ≤ K * f (shift j) := by
    have ht := branching_weight_bound P c j hc x hx.1
    have hidx : shift j+2 = j+c := by dsimp only [shift]; omega
    have hval : ((shift j : ℕ) : ℝ)+1 = ((j+c : ℕ) : ℝ)-1 := by
      have he := congrArg (fun n : ℕ => (n : ℝ)) hidx
      simp only [Nat.cast_add, Nat.cast_ofNat] at he
      push_cast
      linarith only [he]
    rw [show f (shift j) = (((j+c : ℕ) : ℝ)-1)^c * generalPlanarTypeWeight P (j+c) x by
      simp only [f, hval, hidx]
      exact congrArg (fun z : ℝ => z * generalPlanarTypeWeight P (j+c) x) (Real.rpow_natCast _ c)]
    simpa only [K, mul_assoc] using ht
  have hf : Summable f := (actual_moment_radius_comparison P (c:ℝ) hc' c hc
    (by linarith) x ⟨hx.1.le,hx.2⟩).1
  have hf0 (j : ℕ) : 0 ≤ f j := mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (general_planar_type_weight_nonneg P _ _ hx.1.le)
  have hshift : Function.Injective shift := fun _ _ h => Nat.add_right_cancel h
  calc
    _ ≤ ∑' j, K * f (shift j) :=
      (planarVertexWeight_hasSum P c x ⟨hx.1.le,hx.2⟩).summable.tsum_le_tsum hcomp (((hf.comp_injective hshift) : Summable (fun j => f (shift j))).mul_left K)
    _ = K * ∑' j, f (shift j) := tsum_mul_left
    _ ≤ K * areaMoment P c x := mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj hf hf0 hshift) hK


/-- Every local cusp sum costs at most `ε^(3/2 * (1-c))`, uniformly in the
allowable cusp count. The leaf branch is the only one using the lower mark. -/
theorem planarVertexWindow_sum_bound (P : PsiTheory) (A : ℝ) (hA : 0 < A) (c : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical,
      (∑' j, planarVertexWindowWeight P c j x A) ≤
        C * (1-x/xCritical) ^ ((3/2 : ℝ) * (1-(c : ℝ))) := by
  have hevent : ∀ᶠ x in 𝓝[<] xCritical, x ∈ Ioo (0 : ℝ) xCritical := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds]
      with x hxc hxp
    exact ⟨hxp,hxc⟩
  by_cases hc₀ : c = 0
  · subst c
    obtain ⟨B, hB, hmoment⟩ := actual_moment_critical_bound P 2 le_rfl
    let K := xCritical ^ 2 / 2 / A ^ 2
    have hK : 0 < K := by
      dsimp only [K]
      exact div_pos (div_pos (sq_pos_of_pos Analysis.critical_x_pos) (by norm_num))
        (sq_pos_of_pos hA)
    refine ⟨K*B, mul_pos hK hB, ?_⟩
    filter_upwards [hevent, hmoment] with x hx hm
    let ε := 1-x/xCritical
    have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hx.2)
    calc
      _ ≤ K * ε^2 * areaMoment P 2 x := leaf_window_sum_bound P x A ⟨hx.1.le,hx.2⟩ hA
      _ ≤ K * ε^2 * (B * ε ^ (-(2-3/2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := by
        change K * ε^2 * (B * ε ^ (-(2-3/2) : ℝ)) =
          K * B * ε ^ ((3/2 : ℝ) * (1 - ((0 : ℕ) : ℝ)))
        calc
          _ = K * B * (ε^2 * ε ^ (-(2-3/2) : ℝ)) := by ring
          _ = _ := by
            rw [← Real.rpow_two ε, ← Real.rpow_add hε]
            norm_num
  by_cases hc₁ : c = 1
  · subst c
    refine ⟨y₀, y₀_pos, ?_⟩
    filter_upwards [hevent] with x hx
    have hs := (planarVertexWeight_hasSum P 1 x ⟨hx.1.le,hx.2⟩).tsum_eq
    simp only [planarVertexWindowWeight, Nat.one_ne_zero, false_and, ite_false, hs,
      Nat.reduceAdd, Nat.cast_one, sub_self, mul_zero, Real.rpow_zero, mul_one]
    rw [WP.V5.Stage1.SublinearEnvelope.planar_second_inverse P x ⟨hx.1.le,hx.2⟩]
    exact ((inverseY_branch x ⟨hx.1.le,hx.2⟩).1.2).le
  have hc : 2 ≤ c := by omega
  have hc' : (2:ℝ) ≤ c := by exact_mod_cast hc
  obtain ⟨B, hB, hm⟩ := actual_moment_critical_bound P (c:ℝ) hc'
  let K := (2 : ℝ)^c / (xCritical/2)^(c-2) / 2
  have hxc := Analysis.critical_x_pos
  have hhalf : 0 < xCritical / 2 := half_pos hxc
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K*B, mul_pos hK hB, ?_⟩
  filter_upwards [hevent, hm,
      (eventually_gt_nhds (show xCritical/2 < xCritical by linarith)).filter_mono
        nhdsWithin_le_nhds] with x hx hmoment hxhalf
  let ε := 1-x/xCritical
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hxc).mpr hx.2)
  have hε₁ : ε ≤ 1 := sub_le_self _ (div_nonneg hx.1.le hxc.le)
  have hKx : (2 : ℝ)^c / x^(c-2) / 2 ≤ K := by
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos hhalf _)
    exact pow_le_pow_left₀ hhalf.le hxhalf.le _
  simp only [planarVertexWindowWeight, hc₀, false_and, ite_false]
  calc
    _ ≤ (2:ℝ)^c / x^(c-2) / 2 * areaMoment P c x := branching_sum_bound P c hc x hx
    _ ≤ K * areaMoment P c x := mul_le_mul_of_nonneg_right hKx
      (actual_moment_nonnegative P _ x hx.1.le)
    _ ≤ K * B * ε ^ (-((c : ℝ)-3/2)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hmoment hK.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hε hε₁
      (by linarith [show 0 ≤ (c:ℝ) from Nat.cast_nonneg c])) (mul_nonneg hK.le hB.le)

/-- Extending the positive independent local cusp sums in P.1 yields the
factor `ε^(3d/2)` for a fixed incidence shape of root degree `d`. The bound
is uniform in the finite cutoff on local cusps. -/
theorem dense_nonstar_vertex_product_bound (P : PsiTheory) (A : ℝ) (hA : 0 < A)
    (r d : ℕ) (hd : d ≤ r) (c : Fin r → ℕ) (hc : ∑ v, c v = r - d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical, ∀ N : ℕ,
      (∏ v : Fin r, ∑ j : Fin (N+1), planarVertexWindowWeight P (c v) (j : ℕ) x A) ≤
        C * (1-x/xCritical) ^ ((3/2 : ℝ) * (d : ℝ)) := by
  classical
  choose C hC hbound using fun v : Fin r => planarVertexWindow_sum_bound P A hA (c v)
  refine ⟨∏ v, C v, Finset.prod_pos (fun _ _ => hC _), ?_⟩
  have hevent : ∀ᶠ x in 𝓝[<] xCritical, ∀ v, (∑' j,
      planarVertexWindowWeight P (c v) j x A) ≤
        C v * (1-x/xCritical) ^ ((3/2 : ℝ) * (1-(c v : ℝ))) :=
    eventually_all.mpr hbound
  filter_upwards [hevent, self_mem_nhdsWithin,
    (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hsum hxc hx
  intro N
  let ε := 1-x/xCritical
  have hx' : x ∈ Ico (0 : ℝ) xCritical := ⟨hx.le,hxc⟩
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one Analysis.critical_x_pos).mpr hxc)
  have hlocal (v : Fin r) :
      (∑ j : Fin (N+1), planarVertexWindowWeight P (c v) (j : ℕ) x A) ≤
        C v * ε ^ ((3/2 : ℝ) * (1-(c v : ℝ))) := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => planarVertexWindowWeight P (c v) j x A)]
    apply le_trans _ (hsum v)
    exact (planarVertexWindowWeight_summable P _ x A hx').sum_le_tsum _
      (fun j _ => planarVertexWindowWeight_nonneg P _ j x A hx.le)
  have hcast : (∑ v : Fin r, (c v : ℝ)) = (r:ℝ)-(d:ℝ) := by
    exact_mod_cast hc
  have hexp : (∑ v : Fin r, ((3/2 : ℝ) * (1-(c v : ℝ)))) = (3/2 : ℝ) * (d : ℝ) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hcast]
    simp
  calc
    _ ≤ ∏ v : Fin r, C v * ε ^ ((3/2 : ℝ) * (1-(c v : ℝ))) := by
      apply Finset.prod_le_prod₀ _ (fun v _ => hlocal v)
      intro v _
      exact Finset.sum_nonneg (fun j _ => planarVertexWindowWeight_nonneg P _ j x A hx.le)
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hε, hexp]

/-- Arbitrary allowed histograms may be enlarged to all assignments of
local cusp counts. The resulting product bound depends on the fixed shape
and the compact lower mark, uniformly in the cutoff and allowed subset. -/
theorem dense_nonstar_histogram_sum_bound (P : PsiTheory) (A : ℝ) (hA : 0 < A)
    (r d : ℕ) (hd : d ≤ r) (c : Fin r → ℕ) (hc : ∑ v, c v = r - d) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝[<] xCritical, ∀ (N : ℕ) (s : Finset (Fin r → Fin (N+1))),
      (∑ j ∈ s, ∏ v : Fin r, planarVertexWindowWeight P (c v) (j v : ℕ) x A) ≤
        C * (1-x/xCritical) ^ ((3/2 : ℝ) * (d : ℝ)) := by
  classical
  obtain ⟨C, hC, hp⟩ := dense_nonstar_vertex_product_bound P A hA r d hd c hc
  refine ⟨C,hC,?_⟩
  filter_upwards [hp,
    (eventually_gt_nhds Analysis.critical_x_pos).filter_mono nhdsWithin_le_nhds] with x hx hxp
  intro N s
  calc
    _ ≤ ∑ j : Fin r → Fin (N+1), ∏ v : Fin r,
        planarVertexWindowWeight P (c v) (j v : ℕ) x A :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
        Finset.prod_nonneg (fun v _ => planarVertexWindowWeight_nonneg P _ (j v) x A hxp.le))
    _ = ∏ v : Fin r, ∑ j : Fin (N+1), planarVertexWindowWeight P (c v) (j : ℕ) x A := by
      rw [Finset.prod_univ_sum]
      simp only [Fintype.piFinset_univ]
    _ ≤ _ := hx N

end WP.V5.DenseAllrCutCode
