import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableAllocationLower
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.SingleStableMassLower

/-! The complete original physical classified numerator retains a uniform
positive point mass at the mother saddle, including every stable allocation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
universe u v
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry WP.External
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph WP.V5.Stage1.StableGenusGamma
open scoped Topology BigOperators

private theorem stable_allocations_nonempty_for_large_genus
    (w N : ℕ) (hw : 1 ≤ w) (hN : w ≤ N) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i) :
    (stableGenusAllocations w N p).Nonempty := by
  classical
  let r : Fin w := ⟨0,by omega⟩
  let f (i : Fin w) : ℕ := if i=r then N-(w-1) else 1
  have hf (i) : 1 ≤ f i ∧ f i ≤ N := by
    dsimp only [f]
    split <;> omega
  let g (i : Fin w) : Fin (N+1) := ⟨f i,by have := (hf i).2; omega⟩
  refine ⟨g,(mem_stableGenusAllocations _ _ _ _).mpr ⟨?_,?_⟩⟩
  · change (∑ i,f i) = N
    rw [←Finset.sum_erase_add Finset.univ f (Finset.mem_univ r)]
    have ht : (∑ i ∈ Finset.univ.erase r,f i) = ∑ _i ∈ Finset.univ.erase r,1 := by
      apply Finset.sum_congr rfl
      intro i hi
      exact ite_eq_right (Finset.mem_erase.mp hi).1
    rw [ht]
    simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_erase_of_mem (Finset.mem_univ r),
      Finset.card_univ,Fintype.card_fin,f,ite_true]
    omega
  · intro i
    change WP.Stable (f i) (p i)
    unfold WP.Stable
    have := (hf i).1
    have := hp i
    omega

/-- At the original parent saddle, the actual classified allocation and cap
convolution has a uniform lower bound on its normalized mass. The constant
precedes the entire physical length box and every cusp-dominated sequence. -/
theorem classified_endpoint_point_mass_ge (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w d a : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ) (hw : 1 ≤ w)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ c : ℝ, 0 < c ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      ∀ᶠ m in atTop,
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        let x := primitiveSaddleX (gs m) (ns m)
        let Q := classifiedGraphSeries P G b w (gs m-d) q p Lc Ls
        let V := classifiedGraphValue P G b w (gs m-d) q p Lc Ls x
        c*((1-x/xCritical)/Real.sqrt (gs m)) ≤
          PowerSeries.coeff (ns m-a) Q * x^(ns m-a) / V := by
  obtain ⟨D,hD,hCapCoeff⟩ := cap_coefficient_at_twice_arity_lower P G b q hq
  obtain ⟨E,hE,hCapValue⟩ := cap_product_value_uniform_bound P G b q hq hq2 L₀ hL₀
  obtain ⟨K,hK,hAllocLower⟩ := actual_stable_allocation_cusp_mass_ge P hw p hp d (a+2*b)
  let y := xCritical/2
  let B := Real.exp ((((∑ i,p i : ℕ):ℝ)*L₀)/2)
  have hy : 0 < y := div_pos xCritical_pos_parameter (by norm_num)
  have hB : 0 < B := Real.exp_pos _
  refine ⟨(D*y^(2*b))*K/(E*B),by positivity,?_⟩
  intro gs ns hg hd
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hNear := (parent_saddle_tendsto gs ns x hg hd hX).mono_right nhdsWithin_le_nhds
  have hlow : ∀ᶠ m in atTop, y ≤ x m := hNear.eventually
    (eventually_ge_nhds (by dsimp only [y]; linarith [xCritical_pos_parameter]))
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  filter_upwards [hX,hlow,hg.eventually_ge_atTop (d+w),hn.eventually_ge_atTop (a+2*b),
    hAllocLower gs ns hg hd] with m hx hlow hg hn hAlloc
  intro Lc Ls hLc hLs
  let N := gs m-d
  let j := ns m-a
  let C := capProductSeries P G b q Lc
  let A := stableBoundarySeries P G w N p Ls
  let F := stableGenusValue P w N p (x m)
  let V := classifiedGraphValue P G b w N q p Lc Ls (x m)
  let σ := (1-x m/xCritical)/Real.sqrt (gs m)
  have hxI : x m ∈ Ico (0:ℝ) xCritical := ⟨hx.1.1.le,hx.1.2⟩
  have hσ : 0 < σ := div_pos (sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx.1.2))
    (Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < gs m by omega)))
  have hF : 0 < F := by
    dsimp only [F,stableGenusValue]
    apply Finset.sum_pos
    · intro u hu
      exact Finset.prod_pos (fun i _ => markedF_positive_cusp_weight P (u i) (p i)
        (hp i) (((mem_stableGenusAllocations _ _ _ _).mp hu).2 i) (x m) hxI)
    · exact stable_allocations_nonempty_for_large_genus w N hw (by dsimp only [N]; omega) p hp
  have hRoot := stable_boundary_value_sandwich P G w N p hp Ls (fun i t => (hLs i t).1) (x m) hxI
  have hVform : V = capProductValue P G b q Lc (x m)*stableBoundaryValue P G w N p Ls (x m) :=
    classified_graph_value_factorization P G b w N q p hq hq2 hp L₀ hL₀ Lc Ls hLc
      (fun i t => (hLs i t).1) (x m) hxI
  have hc := cap_product_coefficient_nonnegative P G b q hq Lc (fun i t => (hLc i t).1)
  have hCapS := cap_product_hasSum P G b q hq hq2 L₀ hL₀ Lc hLc (x m) ⟨hxI.1,hxI.2.le⟩
  have hCpos := hCapCoeff Lc (fun i t => (hLc i t).1)
  have hCapPos : 0 < capProductValue P G b q Lc (x m) := by
    rw [←hCapS.tsum_eq]
    exact (mul_pos (hD.trans_le hCpos) (pow_pos hx.1.1 (2*b))).trans_le
      (hCapS.summable.le_tsum (2*b) (fun j _ => mul_nonneg (hc j) (pow_nonneg hxI.1 _)))
  have hVpos : 0 < V := by rw [hVform]; exact mul_pos hCapPos (hF.trans_le hRoot.2.1)
  have hBudget : graphBoundaryBudget p Ls ≤ B := graph_budget_length_box p Ls L₀ (fun i t => (hLs i t).2)
  have hVbound : V ≤ E*B*F := by
    rw [hVform,mul_assoc]
    exact mul_le_mul (hCapValue Lc hLc (x m) ⟨hxI.1,hxI.2.le⟩).2
      (hRoot.2.2.trans (mul_le_mul_of_nonneg_right hBudget hF.le)) hRoot.1 hE.le
  have hj : 2*b ≤ j := by dsimp only [j]; omega
  have ha (k : ℕ) := stable_boundary_coefficient_nonnegative P G w N p hp Ls
    (fun i t => (hLs i t).1) k
  have hCoeff : PowerSeries.coeff (2*b) C * PowerSeries.coeff (j-2*b) A ≤
      PowerSeries.coeff j (C*A) := by
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change _ ≤ ∑ n ∈ Finset.range (j+1), PowerSeries.coeff n C*PowerSeries.coeff (j-n) A
    exact Finset.single_le_sum (f := fun n => PowerSeries.coeff n C*PowerSeries.coeff (j-n) A)
      (fun n _ => mul_nonneg (hc n) (ha (j-n))) (Finset.mem_range.mpr (by omega))
  have hStableCoeff : K*σ*F ≤ PowerSeries.coeff (j-2*b) A*(x m)^(j-2*b) := by
    dsimp only [F,stableGenusValue,A]
    rw [stable_boundary_series_literal,map_sum,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_le_sum
    intro u hu
    have hlo := hAlloc u hu
    dsimp only at hlo
    rw [show ns m-(a+2*b) = j-2*b by dsimp only [j]; omega] at hlo
    apply hlo.trans
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hxI.1 _)
    apply coeff_prod_mono Finset.univ
    · intro i _ k
      simpa only [cuspSeries,PowerSeries.coeff_mk] using
        ((WP.V5.Stage1.GraphCoefficient.marked_positiveJets P (u i) (p i) (hp i)).coefficient_nonneg k).1
    · intro i _ k
      simpa only [boundarySeries,PowerSeries.coeff_mk] using
        (boundary_coefficient_sandwich P G (u i) (p i) (hp i) (Ls i) (fun t => (hLs i t).1) k).1
    · intro i _ k
      simpa only [boundarySeries,cuspSeries,PowerSeries.coeff_mk] using
        (boundary_coefficient_sandwich P G (u i) (p i) (hp i) (Ls i) (fun t => (hLs i t).1) k).2.1
  have hw : D*y^(2*b) ≤ PowerSeries.coeff (2*b) C*(x m)^(2*b) :=
    mul_le_mul hCpos (pow_le_pow_left₀ hy.le hlow _) (pow_nonneg hy.le _) (hD.trans_le hCpos).le
  have hNum : (D*y^(2*b))*(K*σ*F) ≤ PowerSeries.coeff j (C*A)*(x m)^j := by
    calc
      _ ≤ (PowerSeries.coeff (2*b) C*(x m)^(2*b))*(PowerSeries.coeff (j-2*b) A*(x m)^(j-2*b)) :=
        mul_le_mul hw hStableCoeff (by positivity)
          (by exact mul_nonneg (hD.trans_le hCpos).le (pow_nonneg hxI.1 _))
      _ = (PowerSeries.coeff (2*b) C*PowerSeries.coeff (j-2*b) A)*(x m)^j := by
        have hPow : (x m)^(2*b)*(x m)^(j-2*b) = (x m)^j := by rw [←pow_add,Nat.add_sub_of_le hj]
        calc
          _ = (PowerSeries.coeff (2*b) C*PowerSeries.coeff (j-2*b) A) *
              ((x m)^(2*b)*(x m)^(j-2*b)) := by ring
          _ = _ := by rw [hPow]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCoeff (pow_nonneg hxI.1 _)
  change ((D*y^(2*b))*K/(E*B))*σ ≤ PowerSeries.coeff j (C*A)*(x m)^j/V
  apply (le_div_iff₀ hVpos).mpr
  calc
    _ ≤ ((D*y^(2*b))*K/(E*B))*σ*(E*B*F) :=
      mul_le_mul_of_nonneg_left hVbound (by positivity)
    _ = (D*y^(2*b))*(K*σ*F) := by field_simp [hE.ne',hB.ne']
    _ ≤ _ := hNum

/-- The full two-sided comparison of the original classified point-mass
scale, with the same physical graph numerator and family of length data. -/
theorem classified_endpoint_point_mass_two_sided (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b w d a : ℕ) (q : Fin b → ℕ) (p : Fin w → ℕ) (hw : 1 ≤ w)
    (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (hp : ∀ i, 1 ≤ p i)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      ∀ᶠ m in atTop,
      ∀ (Lc : ∀ i, Fin (q i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        let x := primitiveSaddleX (gs m) (ns m)
        let Q := classifiedGraphSeries P G b w (gs m-d) q p Lc Ls
        let V := classifiedGraphValue P G b w (gs m-d) q p Lc Ls x
        let s := (1-x/xCritical)/Real.sqrt (gs m)
        let mass := PowerSeries.coeff (ns m-a) Q * x^(ns m-a) / V
        c*s ≤ mass ∧ mass ≤ C*s := by
  obtain ⟨c,hc,hlo⟩ := classified_endpoint_point_mass_ge P G b w d a q p hw hq hq2 hp L₀ hL₀
  obtain ⟨C,hC,hhi⟩ := classified_endpoint_point_mass_le P G b w d q p hq hp L₀ hL₀
  refine ⟨c,C,hc,hC,?_⟩
  intro gs ns hg hd
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  filter_upwards [hlo gs ns hg hd,hhi gs ns hg hd,hn.eventually_ge_atTop a] with m hl hh hm
  intro Lc Ls hLc hLs
  exact ⟨hl Lc Ls hLc hLs,hh a hm Lc Ls hLc hLs⟩

end WP.V5.Stage1.CuspEndpoint
