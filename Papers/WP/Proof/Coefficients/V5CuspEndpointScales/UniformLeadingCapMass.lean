import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.LeadingCapMass

/-! Uniform endpoint for all original bounded cap boundary lengths. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
universe u v

namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.External WP.Analysis WP.RandomGeometry WP.V5.DenseGeometry
open CapRoot CapFunctional EndpointRoot BoundaryGraph ActualBoundaryGraph GraphCoefficient CapProductTails
open scoped Topology BigOperators

private theorem cap_value_uniform_lower (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ D : ℝ, 0 < D ∧ ∀ (L : ∀ i, Fin (p i) → ℝ), (∀ i t, L i t ∈ Icc (0 : ℝ) L₀) →
      ∀ x ∈ Icc (xCritical/2) xCritical, D ≤ capProductValue P G b p L x := by
  let y := xCritical/2
  have hy₀ : 0 < y := div_pos xCritical_pos_parameter (by norm_num)
  have hy : y ∈ Ico (0 : ℝ) xCritical := ⟨hy₀.le, by dsimp [y]; linarith [xCritical_pos_parameter]⟩
  let term (i : Fin b) := realCoeff (iteratedDeriv (p i) (Phi P 0)) 2*y^2
  have hTerm (i : Fin b) : 0 < term i := by
    exact mul_pos (marked_coefficient_pos P 0 (p i) 2 (hp i)
      (by unfold WP.Stable; have := hp i; omega)) (pow_pos hy₀ _)
  refine ⟨∏i, term i, Finset.prod_pos (fun i _ => hTerm i), ?_⟩
  obtain ⟨C,_,hC⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  intro L hL x hx
  calc
    _ ≤ capProductValue P G b p L y := by
      rw [actual_cap_value_product P G b p hp L (fun i t => (hL i t).1) y hy]
      apply Finset.prod_le_prod₀ (fun i _ => (hTerm i).le)
      intro i _
      have hs := single_boundary_hasSum P G 0 (p i) (hp i) (L i) (fun t => (hL i t).1) y hy
      have hle := hs.summable.le_tsum 2 (fun j _ =>
        mul_nonneg (boundary_coefficient_sandwich P G 0 (p i) (hp i) (L i)
          (fun t => (hL i t).1) j).1 (pow_nonneg hy₀.le _))
      rw [hs.tsum_eq] at hle
      exact (mul_le_mul_of_nonneg_right
        (boundary_coefficient_sandwich P G 0 (p i) (hp i) (L i)
          (fun t => (hL i t).1) 2).2.1 (sq_nonneg y)).trans hle
    _ ≤ _ := by
      have hx0 : 0 ≤ x := hy₀.le.trans hx.1
      have hyS := cap_product_hasSum P G b p hp hp2 L₀ hL₀ L hL y ⟨hy.1,hy.2.le⟩
      have hxS := cap_product_hasSum P G b p hp hp2 L₀ hL₀ L hL x ⟨hx0,hx.2⟩
      rw [← hyS.tsum_eq,← hxS.tsum_eq]
      apply hyS.summable.tsum_le_tsum _ hxS.summable
      intro j
      have hh := (hC L hL xCritical ⟨xCritical_pos_parameter.le,le_rfl⟩ j).1
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy.1 hx.1 _)
        (nonneg_of_mul_nonneg_left hh (pow_pos xCritical_pos_parameter _))

/-- Changing the saddle to the endpoint changes the full cap value by an
error tending uniformly to zero on every fixed physical length box. -/
theorem actual_cap_value_saddle_difference (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ m i t, Ls m i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop) :
    Tendsto (fun m => capProductValue P G b p (Ls m) (primitiveSaddleX (gs m) (ns m)) -
      capProductValue P G b p (Ls m) xCritical) atTop (𝓝 0) := by
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hx := (parent_saddle_tendsto gs ns x hg hd hX).mono_right nhdsWithin_le_nhds
  obtain ⟨C,_,hC⟩ := cap_product_real_majorant P G b p hp hp2 L₀ hL₀
  let a (m k : ℕ) := PowerSeries.coeff k (capProductSeries P G b p (Ls m))
  let E (m k : ℕ) := a m k * (x m)^k - a m k * xCritical^k
  have hPair (m k : ℕ) : 0 ≤ a m k ∧ a m k ≤ C*powerTail (-3/2) k / xCritical^k := by
    have hh := hC (Ls m) (hLs m) xCritical ⟨xCritical_pos_parameter.le,le_rfl⟩ k
    exact ⟨nonneg_of_mul_nonneg_left hh.1 (pow_pos xCritical_pos_parameter _),
      (le_div_iff₀ (pow_pos xCritical_pos_parameter _)).mpr hh.2⟩
  have hPoint (k : ℕ) : Tendsto (fun m => E m k) atTop (𝓝 0) := by
    let D := C*powerTail (-3/2) k / xCritical^k
    have h := (((hx.pow k).sub_const (xCritical^k)).norm).const_mul D
    rw [sub_self,norm_zero,mul_zero] at h
    apply squeeze_zero_norm' _ h
    exact Eventually.of_forall (fun m => by
      have hc := hPair m k
      have hE : E m k = a m k * ((x m)^k - xCritical^k) := by unfold E; ring
      rw [hE,norm_mul,Real.norm_eq_abs,abs_of_nonneg hc.1]
      exact mul_le_mul_of_nonneg_right hc.2 (norm_nonneg _))
  have hB : ∀ᶠ m in atTop, ∀ k, ‖E m k‖ ≤ (C+C)*powerTail (-3/2) k := by
    filter_upwards [hX] with m hm k
    have h0 := hC (Ls m) (hLs m) (x m) ⟨hm.1.1.le,hm.1.2.le⟩ k
    have h1 := hC (Ls m) (hLs m) xCritical ⟨xCritical_pos_parameter.le,le_rfl⟩ k
    calc
      _ ≤ ‖a m k * (x m)^k‖ + ‖a m k * xCritical^k‖ := norm_sub_le _ _
      _ ≤ C*powerTail (-3/2) k + C*powerTail (-3/2) k := by
        rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h0.1,abs_of_nonneg h1.1]
        exact add_le_add h0.2 h1.2
      _ = _ := by ring
  have ht := tendsto_tsum_of_dominated_convergence
    ((powerTail_summable (-3/2) (by norm_num)).mul_left (C+C)) hPoint hB
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards [hX] with m hm
  have h0 := cap_product_hasSum P G b p hp hp2 L₀ hL₀ (Ls m) (hLs m)
    (x m) ⟨hm.1.1.le,hm.1.2.le⟩
  have h1 := cap_product_hasSum P G b p hp hp2 L₀ hL₀ (Ls m) (hLs m)
    xCritical ⟨xCritical_pos_parameter.le,le_rfl⟩
  dsimp only [E,a]
  rw [h0.summable.tsum_sub h1.summable,h0.tsum_eq,h1.tsum_eq]

/-- The ratio law remains valid when all actual cap boundary lengths move
arbitrarily in their fixed box. No convergence of the lengths is required. -/
theorem actual_leading_moving_cap_mass_ratio_endpoint
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (Ls : ℕ → ∀ i, Fin (p i) → ℝ)
    (hLs : ∀ m i t, Ls m i t ∈ Icc (0 : ℝ) L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop)
    (a c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun m => leadingCapRootMass P G b p (Ls m) (gs m) (ns m) a c /
      cuspMass P (gs m) 1 (ns m-1) (primitiveSaddleX (gs m) (ns m))) atTop (𝓝 1) := by
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  let V (m : ℕ) := capProductValue P G b p (Ls m) (x m)
  let B (m : ℕ) := realCoeff (iteratedDeriv 1 (Phi P (gs m))) (ns m-1)
  let Z (m : ℕ) := PowerSeries.coeff (ns m-a) (capRootSeries P G b p (Ls m) (gs m) c) /
    ((ns m : ℝ)^(c-1)*(x m)^((a : ℤ)-(c : ℤ))*B m)
  let D (m : ℕ) := (markedF P (gs m) c (x m) / markedF P (gs m) 1 (x m)) /
    ((ns m : ℝ)/x m)^(c-1)
  have hX := leading_parent_saddle_eventual_spec gs ns hg hd
  have hx := (parent_saddle_tendsto gs ns x hg hd hX).mono_right nhdsWithin_le_nhds
  obtain ⟨v,hv,hvL⟩ := cap_value_uniform_lower P G b p hp hp2 L₀ hL₀
  have hvE : ∀ᶠ m in atTop, v ≤ V m := by
    filter_upwards [hX, hx.eventually (eventually_gt_nhds (by linarith [xCritical_pos_parameter] :
        xCritical/2 < xCritical))] with m hm hlow
    exact hvL (Ls m) (hLs m) (x m) ⟨hlow.le,hm.1.2.le⟩
  have hcap := actual_cap_value_saddle_difference P G b p hp hp2 L₀ hL₀ Ls hLs gs ns hg hd
  let Box : Set (∀ i, Fin (p i) → ℝ) := {L | ∀ i t, L i t ∈ Icc (0 : ℝ) L₀}
  have hErr : Tendsto (fun m => Z m-capProductValue P G b p (Ls m) xCritical) atTop (𝓝 0) := by
    apply WP.V5.DenseLeading.dense_sequential_transfer Box (fun _ _=>0)
      (fun _ _=>⟨le_rfl,hL₀⟩) (fun g n L => capRootError P G b p L g n a c) _ gs ns hg hd Ls hLs
    intro n hn L hs
    exact actual_cap_root_varying_box P G b p hp hp2 L₀ hL₀ L hs n hn a c hc
  have hsub : Tendsto (fun m => Z m-V m) atTop (𝓝 0) := by
    have ht := hErr.sub hcap
    rw [sub_self] at ht
    apply ht.congr
    intro m
    dsimp only [V,x]
    ring
  have hnrm : Tendsto (fun m => (Z m-V m)/V m) atTop (𝓝 0) := by
    have hu := hsub.norm.div_const v
    rw [norm_zero,zero_div] at hu
    apply squeeze_zero_norm' _ hu
    filter_upwards [hvE] with m hm
    rw [norm_div,Real.norm_eq_abs (V m),abs_of_pos (hv.trans_le hm)]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hv hm
  have hRV : Tendsto (fun m => Z m/V m) atTop (𝓝 1) := by
    have h := hnrm.add_const 1
    simp only [zero_add] at h
    apply h.congr'
    filter_upwards [hvE] with m hm
    rw [sub_div,div_self (hv.trans_le hm).ne',sub_add_cancel]
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  have hD : Tendsto D atTop (𝓝 1) := by
    rcases hc with rfl | rfl
    · apply tendsto_const_nhds.congr'
      filter_upwards [hX] with m hm
      have hP : markedF P (gs m) 1 (x m) ≠ 0 :=
        (marked_real_positive P (gs m) 1 le_rfl (x m) hm.1).ne'
      simp only [D,Nat.sub_self,pow_zero,div_one,div_self hP]
    · simpa only [D,x,markedF,show (2 : ℕ)-1=1 by norm_num,pow_one] using
        root_derivative_at_primitive_saddle P gs ns hg hn
  have hh := hRV.div hD (by norm_num : (1 : ℝ) ≠ 0)
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards [hX,hg.eventually_ge_atTop 1,hn.eventually_ge_atTop (max 2 a)] with m hm hgm hnm
  have hc' : 1 ≤ c := by rcases hc with rfl | rfl <;> decide
  have hF := (marked_real_positive P (gs m) 1 le_rfl (x m) hm.1).ne'
  have hB := (marked_coefficient_pos P (gs m) 1 (ns m-1) le_rfl
    (by unfold WP.Stable; omega)).ne'
  have hMass : cuspMass P (gs m) 1 (ns m-1) (x m) ≠ 0 :=
    div_ne_zero (mul_ne_zero hB (pow_ne_zero _ hm.1.1.ne')) hF
  rw [leading_cap_mass_factor P G b p (Ls m) (gs m) (ns m) a c hgm
    ((le_max_left _ _).trans hnm) ((le_max_right _ _).trans hnm) hc']
  change Z m / V m / D m =
    ((Z m / V m) * cuspMass P (gs m) 1 (ns m-1) (x m) / D m) /
      cuspMass P (gs m) 1 (ns m-1) (x m)
  rw [div_right_comm (Z m/V m*cuspMass P (gs m) 1 (ns m-1) (x m)) (D m),
    mul_div_cancel_right₀ _ hMass]

/-- The positive endpoint point-mass constant holds uniformly over the
whole bounded physical length box, including simultaneously varying boundaries. -/
theorem actual_leading_cap_mass_endpoint_uniform
    (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (p : Fin b → ℕ) (hp : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun m => (ns m : ℝ)/(gs m : ℝ)) atTop atTop)
    (a c : ℕ) (hc : c=1 ∨ c=2) :
    TendstoUniformlyOn (fun m L => leadingCapRootMass P G b p L (gs m) (ns m) a c /
      ((1-primitiveSaddleX (gs m) (ns m)/xCritical)/Real.sqrt (gs m)))
      (fun _ => (1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2 : ℝ)) atTop
      {L | ∀ i t, L i t ∈ Icc (0 : ℝ) L₀} := by
  classical
  let Box : Set (∀ i, Fin (p i) → ℝ) := {L | ∀ i t, L i t ∈ Icc (0 : ℝ) L₀}
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  let K := (1/Real.sqrt (2*Real.pi))/Real.sqrt (5/2 : ℝ)
  let F (m : ℕ) (L : ∀ i, Fin (p i) → ℝ) :=
    leadingCapRootMass P G b p L (gs m) (ns m) a c / ((1-x m/xCritical)/Real.sqrt (gs m))
  have hseq (Ls : ℕ → ∀ i, Fin (p i) → ℝ) (hLs : ∀ m, Ls m ∈ Box) :
      Tendsto (fun m => F m (Ls m)) atTop (𝓝 K) := by
    have h := (actual_leading_moving_cap_mass_ratio_endpoint P G b p hp hp2 L₀ hL₀ Ls hLs
      gs ns hg hd a c hc).mul (actual_parent_saddle_mass_endpoint P gs ns hg hd)
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [leading_parent_saddle_eventual_spec gs ns hg hd,hg.eventually_ge_atTop 1]
      with m hm hgm
    have hF := (marked_real_positive P (gs m) 1 le_rfl (x m) hm.1).ne'
    have hB := (marked_coefficient_pos P (gs m) 1 (ns m-1) le_rfl
      (by unfold WP.Stable; omega)).ne'
    have hMass : cuspMass P (gs m) 1 (ns m-1) (x m) ≠ 0 :=
      div_ne_zero (mul_ne_zero hB (pow_ne_zero _ hm.1.1.ne')) hF
    change leadingCapRootMass P G b p (Ls m) (gs m) (ns m) a c /
      cuspMass P (gs m) 1 (ns m-1) (x m) *
      (cuspMass P (gs m) 1 (ns m-1) (x m) / ((1-x m/xCritical)/Real.sqrt (gs m))) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ hMass]
  change TendstoUniformlyOn F (fun _ => K) atTop Box
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro η hη
  by_contra hnot
  have hbad : ∃ᶠ m in atTop, ∃ L ∈ Box, η ≤ dist K (F m L) := by
    simpa only [not_forall,not_imp,not_lt,exists_prop] using not_eventually.mp hnot
  have hchoose (m : ℕ) : ∃ L ∈ Box,
      (∃ L' ∈ Box, η ≤ dist K (F m L')) → η ≤ dist K (F m L) := by
    by_cases h : ∃ L ∈ Box, η ≤ dist K (F m L)
    · obtain ⟨L,hL,hbadL⟩ := h
      exact ⟨L,hL,fun _ => hbadL⟩
    · exact ⟨fun _ _=>0,fun _ _=>⟨le_rfl,hL₀⟩,fun hf=>False.elim (h hf)⟩
  choose Ls hLs hfail using hchoose
  obtain ⟨m,hs,hl⟩ := (hbad.and_eventually (Metric.tendsto_nhds.mp (hseq Ls hLs) η hη)).exists
  exact (not_lt_of_ge (hfail m hs)) (by simpa only [dist_comm] using hl)

end WP.V5.Stage1.CuspEndpoint
