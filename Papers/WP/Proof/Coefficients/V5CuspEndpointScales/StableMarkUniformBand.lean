import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.FixedStableMassPrefix

/-! All actual stable marked law components assign a uniform positive
mass to a bounded window centered at their saddle model mean. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry
open WP.V5.Stage1.NormalizedRadius
open scoped Topology BigOperators

theorem endpoint_mark_band_scales :
    ∀ᶠ x in 𝓝[<] xCritical,
      let e := 1-x/xCritical
      0 < x ∧ x < xCritical ∧ 0 < e ∧ e < 1/4 ∧
        1 ≤ e*Psi x ∧ e*Psi x ≤ 2 ∧
        1/2 ≤ e*Real.sqrt (euler Psi x) ∧ e*Real.sqrt (euler Psi x) ≤ 2 := by
  have hPos : ∀ᶠ x in 𝓝[<] xCritical, 0 < x :=
    nhdsWithin_le_nhds (eventually_gt_nhds xCritical_pos_parameter)
  have hlt : ∀ᶠ x in 𝓝[<] xCritical, x < xCritical := self_mem_nhdsWithin
  have hE : Tendsto (fun x:ℝ => 1-x/xCritical) (𝓝[<] xCritical) (𝓝 0) := by
    have h : ContinuousAt (fun x:ℝ => 1-x/xCritical) xCritical := by fun_prop
    simpa only [div_self xCritical_pos_parameter.ne',sub_self] using h.tendsto.mono_left nhdsWithin_le_nhds
  have hv := (tendsto_id.mono_left nhdsWithin_le_nhds).mul varianceScale_critical_tendsto
  rw [mul_div_cancel₀ _ xCritical_pos_parameter.ne'] at hv
  have ht : Tendsto (fun x => (1-x/xCritical)*Real.sqrt (euler Psi x))
      (𝓝[<] xCritical) (𝓝 (Real.sqrt (5/4:ℝ))) := by
    apply hv.sqrt.congr'
    filter_upwards [hPos,hlt] with x hpx hxc
    have he := (sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hxc)).le
    have huu : 0 ≤ euler Psi x := mul_nonneg hpx.le (Psi_deriv_pos_interior _ ⟨hpx.le,hxc⟩).le
    change Real.sqrt (x*varianceScale x) = _
    have eq : x*varianceScale x = euler Psi x*(1-x/xCritical)^2 := by unfold euler varianceScale; ring
    rw [eq,Real.sqrt_mul huu,Real.sqrt_sq he,mul_comm]
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5/4:ℝ))
  have hS := Ioo_mem_nhds (show 1/2 < Real.sqrt (5/4:ℝ) by nlinarith [hs,Real.sqrt_nonneg (5/4:ℝ)])
    (show Real.sqrt (5/4:ℝ) < 2 by nlinarith [hs,Real.sqrt_nonneg (5/4:ℝ)])
  have hM := critical_Psi_epsilon_tendsto.eventually
    (Ioo_mem_nhds (by norm_num : (1:ℝ)<5/4) (by norm_num : (5/4:ℝ)<2))
  filter_upwards [hPos,hlt,hE.eventually_lt_const (by norm_num : (0:ℝ)<1/4),
    hM,ht.eventually hS] with x h0 hx hE hM hS
  refine ⟨h0,hx,sub_pos.mpr ((div_lt_one xCritical_pos_parameter).mpr hx),hE,?_,?_,hS.1.le,hS.2.le⟩
  · simpa only [mul_comm] using hM.1.le
  · simpa only [mul_comm] using hM.2.le

/-- With fixed marking order, every actual stable genus, including all small
genera, has a uniform positive mass in a fixed number of its own model
standard deviations at every sufficiently critical physical tilt. -/
theorem actual_stable_marked_positive_centered_band (P : PsiTheory)
    (p : ℕ) (hp : 1 ≤ p) :
    ∃ b D x₀ : ℝ, 0 < b ∧ 0 < D ∧ 0 < x₀ ∧ x₀ < xCritical ∧
      ∀ (g : ℕ), WP.Stable g p → ∀ x ∈ Ioo x₀ xCritical,
      let H := (complexity g p:ℝ)
      let μ := H*Psi x
      let σ := Real.sqrt (H*euler Psi x)
      ∃ J : Finset ℕ, (∀ j ∈ J, |(j:ℝ)-μ| ≤ D*σ) ∧
        b ≤ ∑ j ∈ J, cuspMass P g p j x := by
  classical
  obtain ⟨b,M,hb,hM,hLarge⟩ := actual_stable_marked_integer_band_mass_ge P p hp
  let B := ⌈M⌉₊+1
  let Small := {g : Fin (B+1) // WP.Stable g.val p}
  have hSmall (g : Small) : ∃ D z : ℝ, 0 < D ∧ 0 < z ∧ z < xCritical ∧
      ∀ x ∈ Ioo z xCritical, (1/2:ℝ) ≤
        ∑ j ∈ Finset.range ⌈D/(1-x/xCritical)⌉₊, cuspMass P g.val.val p j x :=
    actual_fixed_stable_mark_mass_prefix P g.val.val p hp g.property
  choose C z hC hz hzc hCut using hSmall
  let D : ℝ := 1+∑ g : Small,C g
  have hD : 0 < D := zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun g _ => (hC g).le)))
  let R := max 1 (2*(D+2*M))
  let b₀ := min b (1/2:ℝ)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hb₀ : 0 < b₀ := lt_min hb (by norm_num)
  have hAll : ∀ᶠ x in 𝓝[<] xCritical, ∀ g : Small,
      (1/2:ℝ) ≤ ∑ j ∈ Finset.range ⌈C g/(1-x/xCritical)⌉₊, cuspMass P g.val.val p j x := by
    apply Filter.eventually_all.mpr
    intro g
    have hz' : ∀ᶠ x in 𝓝[<] xCritical, z g < x :=
      nhdsWithin_le_nhds (eventually_gt_nhds (hzc g))
    filter_upwards [hz', (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[<] xCritical, x < xCritical)] with x hZX hx
    exact hCut g x ⟨hZX,hx⟩
  let Good (x:ℝ) : Prop :=
    let e := 1-x/xCritical
    (0 < x ∧ x < xCritical ∧ 0 < e ∧ e < 1/4 ∧ 1 ≤ e*Psi x ∧ e*Psi x ≤ 2 ∧
        1/2 ≤ e*Real.sqrt (euler Psi x) ∧ e*Real.sqrt (euler Psi x) ≤ 2) ∧
    ∀ g : Small, (1/2:ℝ) ≤ ∑ j ∈ Finset.range ⌈C g/(1-x/xCritical)⌉₊, cuspMass P g.val.val p j x
  have hGood : ∀ᶠ x in 𝓝[<] xCritical, Good x := endpoint_mark_band_scales.and hAll
  rw [eventually_nhdsWithin_iff] at hGood
  obtain ⟨δ,hδ,hNear⟩ := Metric.eventually_nhds_iff.mp hGood
  let x₀ := max (xCritical/2) (xCritical-δ/2)
  have hx₀ : 0 < x₀ := (half_pos xCritical_pos_parameter).trans_le (le_max_left _ _)
  have hx₀c : x₀ < xCritical := max_lt_iff.mpr
    ⟨half_lt_self xCritical_pos_parameter, by linarith⟩
  refine ⟨b₀,R,x₀,hb₀,hR,hx₀,hx₀c,?_⟩
  intro g hg x hx H μ σ
  obtain ⟨hScale,hSmallMass⟩ : Good x := hNear (by
    rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hx.2)]
    have hcut : xCritical-δ/2 ≤ x₀ := le_max_right _ _
    linarith [hx.1]) hx.2
  let ε := 1-x/xCritical
  obtain ⟨hx0,hxc,hε,hεsmall,hΨ₁,hΨ₂,hW₁,hW₂⟩ := hScale
  have hHnat : 1 ≤ complexity g p := by unfold WP.Stable complexity at *; omega
  have hH : 1 ≤ H := by
    change (1:ℝ) ≤ (complexity g p:ℝ)
    exact_mod_cast hHnat
  have hEul : 0 ≤ euler Psi x := mul_nonneg hx0.le (Psi_deriv_pos_interior _ ⟨hx0.le,hxc⟩).le
  have hSqrtH : 1 ≤ Real.sqrt H := by simpa using Real.sqrt_le_sqrt hH
  have hSqrtEul : 1 ≤ Real.sqrt (euler Psi x) := by
    apply (le_of_mul_le_mul_left _ hε)
    linarith
  have hσ : 1 ≤ σ := by
    change 1 ≤ Real.sqrt (H*euler Psi x)
    rw [Real.sqrt_mul (zero_le_one.trans hH)]
    exact one_le_mul_of_one_le_of_one_le hSqrtH hSqrtEul
  have hPsi : 1 ≤ Psi x := by
    apply (le_of_mul_le_mul_left _ hε)
    linarith
  have hμ : 0 ≤ μ := mul_nonneg (zero_le_one.trans hH) (zero_le_one.trans hPsi)
  by_cases hGM : M ≤ H
  · have hSize : M ≤ min H μ :=
      le_min hGM (hGM.trans (le_mul_of_one_le_right (zero_le_one.trans hH) hPsi))
    let k := ⌊μ⌋₊
    let N := ⌊σ⌋₊+1
    let inc : ℕ ↪ ℕ := ⟨(k+·),fun _ _ h => Nat.add_left_cancel h⟩
    let J := (Finset.range N).map inc
    refine ⟨J,?_,?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hj
      have hic : (i:ℝ) ≤ σ := (by exact_mod_cast
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) : (i:ℝ) ≤ ⌊σ⌋₊).trans
          (Nat.floor_le (zero_le_one.trans hσ))
      have h : |((k+i:ℕ):ℝ)-μ| ≤ σ := by
        rw [abs_le,Nat.cast_add]
        have hk0 := Nat.lt_floor_add_one μ
        have hk1 := Nat.floor_le hμ
        change μ < (k:ℝ)+1 at hk0
        change (k:ℝ) ≤ μ at hk1
        have hi0 : (0:ℝ) ≤ i := by positivity
        constructor <;> linarith
      exact h.trans (le_mul_of_one_le_left (zero_le_one.trans hσ) (le_max_left _ _))
    · rw [Finset.sum_map]
      exact (min_le_left _ _).trans (hLarge g x ⟨hx0,hxc⟩ hSize hσ)
  · have hLess := lt_of_not_ge hGM
    have hG : g ≤ B := by
      have hh : g ≤ complexity g p+1 := by unfold complexity; omega
      have hHc : complexity g p ≤ ⌈M⌉₊ := by
        have hceil : (complexity g p:ℝ) ≤ ⌈M⌉₊ := hLess.le.trans (Nat.le_ceil M)
        exact_mod_cast hceil
      omega
    let t : Small := ⟨⟨g,Nat.lt_succ_of_le hG⟩,hg⟩
    let J := Finset.range ⌈C t/ε⌉₊
    refine ⟨J,?_,(min_le_right _ _).trans (hSmallMass t)⟩
    intro j hj
    have hj' : (j:ℝ) < C t/ε := Nat.lt_ceil.mp (Finset.mem_range.mp hj)
    have hCmax : C t ≤ D := by
      have := Finset.single_le_sum (f := C) (fun j _ => (hC j).le) (Finset.mem_univ t)
      dsimp only [D]
      linarith
    have hModel : ε*μ ≤ 2*M := by
      change ε*(H*Psi x) ≤ _
      rw [mul_left_comm]
      exact (mul_le_mul_of_nonneg_left hΨ₂ (zero_le_one.trans hH)).trans (by linarith)
    have hAbs : |(j:ℝ)-μ| ≤ (j:ℝ)+μ := by
      rw [abs_le]
      have h0 : (0:ℝ) ≤ j := by positivity
      constructor <;> linarith
    have hgrow : ε*σ ≥ 1/2 := by
      change ε*Real.sqrt (H*euler Psi x) ≥ 1/2
      rw [Real.sqrt_mul (zero_le_one.trans hH),mul_left_comm]
      exact hW₁.trans (le_mul_of_one_le_left (by linarith) hSqrtH)
    have hhj : (j:ℝ)*ε < C t := (lt_div_iff₀ hε).mp hj'
    have hBound : ε*|(j:ℝ)-μ| ≤ D+2*M := by
      have hb := mul_le_mul_of_nonneg_left hAbs hε.le
      rw [mul_add,mul_comm ε (j:ℝ)] at hb
      linarith
    apply (le_of_mul_le_mul_left _ hε)
    calc
      _ ≤ D+2*M := hBound
      _ = (2*(D+2*M))*(1/2) := by ring
      _ ≤ R*(ε*σ) := mul_le_mul (le_max_right _ _) hgrow (by norm_num) hR.le
      _ = _ := by ring

end WP.V5.Stage1.CuspEndpoint
