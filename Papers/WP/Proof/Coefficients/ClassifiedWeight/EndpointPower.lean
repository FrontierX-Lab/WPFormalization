import Papers.WP.Proof.Coefficients.ClassifiedWeight.Profile
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.Complete

/-! The diverging-genus endpoint power of the actual classified graph weight, (U.2). -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4500000
open Set Filter Real
open scoped Topology BigOperators
universe u v

namespace WP.V5.Stage1.ClassifiedWeight
open WP WP.External WP.RandomGeometry WP.V5.Stage1.ActualBoundaryGraph
open WP.V5.Stage1.ClassifiedCoefficient WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.CuspEndpoint

private def rhoConstant : ℝ := 3 / ((Analysis.criticalB / 2) / xCritical)^(1/2:ℝ)
private def actionConstant : ℝ := ((2/15:ℝ)*Analysis.criticalB*3^(3/2:ℝ)) /
  ((Analysis.criticalB / 2) / xCritical)^(5/4:ℝ)

private theorem rhoConstant_pos : 0 < rhoConstant := by
  dsimp only [rhoConstant]
  positivity [Analysis.criticalB_pos,Analysis.xCritical_pos_parameter]

private theorem actionConstant_pos : 0 < actionConstant := by
  dsimp only [actionConstant]
  positivity [Analysis.criticalB_pos,Analysis.xCritical_pos_parameter]

private theorem endpoint_scaled_factors (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop) :
    let x := fun j => primitiveSaddleX (gs j) (ns j)
    let ε := fun j => 1-x j/xCritical
    Tendsto x atTop (𝓝 xCritical) ∧
    Tendsto (fun j => (gs j:ℝ)/(ns j:ℝ)/ε j) atTop (𝓝 (2/5)) ∧
    Tendsto (fun j => r (inverseY (x j))/(ε j)^(1/2:ℝ)) atTop (𝓝 rhoConstant) ∧
    Tendsto (fun j => Z (inverseY (x j))/(ε j)^(5/4:ℝ)) atTop (𝓝 actionConstant) ∧
    ∀ᶠ j in atTop, 0 < ε j ∧ 0 < x j ∧ 0 < gs j ∧ 0 < ns j ∧
      0 < r (inverseY (x j)) ∧ 0 < Z (inverseY (x j)) := by
  dsimp only
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let ε := fun j => 1-x j/xCritical
  have hxs : ∀ᶠ j in atTop, x j ∈ Ioo 0 xCritical ∧ (2*(gs j:ℝ)-1)*Psi (x j) = (ns j:ℝ)-1 := by
    filter_upwards [hg.eventually_ge_atTop 1,(cusp_count_tendsto gs ns hg hd).eventually_ge_atTop 2] with j hgj hnj
    have hnj' : 2 ≤ ns j := by exact_mod_cast hnj
    exact literal_parent_saddle_spec (gs j) (ns j) hgj hnj'
  have hx0 := (parent_saddle_tendsto gs ns x hg hd hxs).mono_right nhdsWithin_le_nhds
  have hε0 := (cusp_parent_endpoint_scales_proved gs ns x hg hd hxs).1
  have hY := parent_coordinate_tendsto gs ns x hg hd hxs
  have hρ : Tendsto (fun j => r (inverseY (x j))/(ε j)^(1/2:ℝ)) atTop (𝓝 rhoConstant) := by
    apply (critical_root_cusp_ratio.comp hY).congr'
    filter_upwards [hxs] with j hj
    dsimp only [Function.comp_def,ε]
    rw [(inverseY_branch (x j) ⟨hj.1.1.le,hj.1.2⟩).2,Real.rpow_eq_pow]
  have hZ : Tendsto (fun j => Z (inverseY (x j))/(ε j)^(5/4:ℝ)) atTop (𝓝 actionConstant) := by
    apply (critical_action_cusp_ratio.comp hY).congr'
    filter_upwards [hxs] with j hj
    dsimp only [Function.comp_def,ε]
    rw [(inverseY_branch (x j) ⟨hj.1.1.le,hj.1.2⟩).2,Real.rpow_eq_pow]
  have hgood : ∀ᶠ j in atTop, 0 < ε j ∧ 0 < x j ∧ 0 < gs j ∧ 0 < ns j ∧
      0 < r (inverseY (x j)) ∧ 0 < Z (inverseY (x j)) := by
    filter_upwards [hxs,hg.eventually_gt_atTop 0,(cusp_count_tendsto gs ns hg hd).eventually_gt_atTop 0] with j hj hg' hn'
    have hYj := (inverseY_branch (x j) ⟨hj.1.1.le,hj.1.2⟩).1
    exact ⟨sub_pos.mpr ((div_lt_one Analysis.xCritical_pos_parameter).mpr hj.1.2),hj.1.1,hg',
      by exact_mod_cast hn',r_pos _ hYj,Analysis.marked_Z_pos _ hYj⟩
  have hgn := (hε0.inv₀ (by norm_num : (1:ℝ) ≠ 0)).const_mul (2/5:ℝ)
  simp only [inv_one,mul_one] at hgn
  refine ⟨hx0,?_,hρ,hZ,hgood⟩
  apply hgn.congr'
  filter_upwards [hgood] with j hj
  have hg' : 0 < (gs j:ℝ) := by exact_mod_cast hj.2.2.1
  have hn' : 0 < (ns j:ℝ) := by exact_mod_cast hj.2.2.2.1
  change (2/5:ℝ)*(ε j/(5*(gs j:ℝ)/(2*(ns j:ℝ))))⁻¹ = (gs j:ℝ)/(ns j:ℝ)/ε j
  field_simp [hj.1.ne',hg'.ne',hn'.ne']

private theorem factor_power_rewrite (h₀ k σ u₀ v₀ w c a : ℕ) (X ε g n ρ Zs : ℝ)
    (hε : 0 < ε) (hg : 0 < g) (hn : 0 < n) (hρ : 0 < ρ) (hZ : 0 < Zs) :
    let D : ℝ := 2*(h₀:ℝ)+k-2*c+1-u₀
    let s : ℝ := ((k:ℝ)-2*σ-u₀-2*v₀-1)/2
    let R : ℝ := 2*(h₀:ℝ)+k-u₀+w-c-1
    let B : ℝ := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    n*X^(((a:ℕ):ℤ)-1)*(Zs^(2*(h₀:ℤ)+k-2*c+1-u₀)*ρ^s*g^(2*(c:ℤ)-2*h₀-k+u₀-w))/n^c =
      (X^(((a:ℕ):ℤ)-1)*(g/n/ε)^((c:ℝ)-1)*(Zs/ε^(5/4:ℝ))^D*(ρ/ε^(1/2:ℝ))^s)*g^(-R)*ε^B := by
  dsimp only
  let D : ℝ := 2*(h₀:ℝ)+k-2*c+1-u₀
  let s : ℝ := ((k:ℝ)-2*σ-u₀-2*v₀-1)/2
  let e : ℝ := 2*(c:ℝ)-2*h₀-k+u₀-w
  let R : ℝ := 2*(h₀:ℝ)+k-u₀+w-c-1
  let B : ℝ := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
  have hD : Zs^(2*(h₀:ℤ)+k-2*c+1-u₀) = Zs^D := by rw [←rpow_intCast];push_cast;rfl
  have he : g^(2*(c:ℤ)-2*h₀-k+u₀-w) = g^e := by rw [←rpow_intCast];push_cast;rfl
  change n*X^(((a:ℕ):ℤ)-1)*(Zs^(2*(h₀:ℤ)+k-2*c+1-u₀)*ρ^s*g^(2*(c:ℤ)-2*h₀-k+u₀-w))/n^c =
      (X^(((a:ℕ):ℤ)-1)*(g/n/ε)^((c:ℝ)-1)*(Zs/ε^(5/4:ℝ))^D*(ρ/ε^(1/2:ℝ))^s)*g^(-R)*ε^B
  rw [hD,he]
  have hB : B = (c-1:ℝ) + (5/4:ℝ)*D + (1/2:ℝ)*s := by dsimp only [B,D,s];ring
  have hR : -R = e-((c:ℝ)-1) := by dsimp only [R,e];ring
  have hN : n^((c:ℝ)-1) = n^c/n := by rw [rpow_sub hn,rpow_natCast,rpow_one]
  have hZpow : (ε^(5/4:ℝ))^D = ε^((5/4:ℝ)*D) := by rw [rpow_mul hε.le]
  have hRpow : (ε^(1/2:ℝ))^s = ε^((1/2:ℝ)*s) := by rw [rpow_mul hε.le]
  rw [hB,rpow_add hε,rpow_add hε,hR,rpow_sub hg e ((c:ℝ)-1),
    div_rpow (div_nonneg hg.le hn.le) hε.le,div_rpow hg.le hn.le,
    div_rpow hZ.le (rpow_pos_of_pos hε _).le,div_rpow hρ.le (rpow_pos_of_pos hε _).le,
    hZpow,hRpow,hN]
  field_simp [(rpow_pos_of_pos hε ((c:ℝ)-1)).ne',
    (rpow_pos_of_pos hε ((5/4:ℝ)*D)).ne',(rpow_pos_of_pos hε ((1/2:ℝ)*s)).ne',
    (rpow_pos_of_pos hg ((c:ℝ)-1)).ne',hn.ne']

/-- Transfer the actual parent-saddle profile to its two endpoint powers.
All constants are common to every sequence with diverging genus and cusp density. -/
theorem pattern_scale_cusp_endpoint_bound (h₀ k σ u₀ v₀ w c a : ℕ) :
    let R : ℝ := 2*(h₀:ℝ)+k-u₀+w-c-1
    let B : ℝ := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    ∃ K : ℝ, 0 < K ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop → ∀ᶠ j in atTop,
      let x := primitiveSaddleX (gs j) (ns j)
      (ns j:ℝ)*x^((a:ℤ)-1)*patternScale h₀ k σ u₀ v₀ w c (gs j) x/(ns j:ℝ)^c ≤
        K*(gs j:ℝ)^(-R)*(1-x/xCritical)^B := by
  dsimp only
  let D : ℝ := 2*(h₀:ℝ)+k-2*c+1-u₀
  let s : ℝ := ((k:ℝ)-2*σ-u₀-2*v₀-1)/2
  let K : ℝ := xCritical^((a:ℤ)-1)*(2/5:ℝ)^((c:ℝ)-1)*actionConstant^D*rhoConstant^s
  have hxc := Analysis.xCritical_pos_parameter
  have hK : 0 < K := mul_pos (mul_pos (mul_pos (zpow_pos hxc _) (rpow_pos_of_pos (by norm_num) _))
    (rpow_pos_of_pos actionConstant_pos _)) (rpow_pos_of_pos rhoConstant_pos _)
  refine ⟨K+1,by linarith,?_⟩
  intro gs ns hg hd
  let x := fun j => primitiveSaddleX (gs j) (ns j)
  let ε := fun j => 1-x j/xCritical
  obtain ⟨hx,hn,hr,hZ,hpos⟩ := endpoint_scaled_factors gs ns hg hd
  have hf := (((hx.zpow₀ ((a:ℤ)-1) (Or.inl hxc.ne')).mul
    (hn.rpow_const (Or.inl (by norm_num)) (p := (c:ℝ)-1))).mul
      (hZ.rpow_const (Or.inl actionConstant_pos.ne') (p := D))).mul
        (hr.rpow_const (Or.inl rhoConstant_pos.ne') (p := s))
  have hb := hf.eventually (eventually_lt_nhds (lt_add_one K))
  filter_upwards [hb,hpos] with j hj hgood
  obtain ⟨heps,_hxj,hgj,hnj,hrj,hZj⟩ := hgood
  have hgpos : 0 < (gs j:ℝ) := by exact_mod_cast hgj
  have hnpos : 0 < (ns j:ℝ) := by exact_mod_cast hnj
  simp only [patternScale,Real.rpow_eq_pow]
  rw [factor_power_rewrite h₀ k σ u₀ v₀ w c a (x j) (ε j) (gs j) (ns j)
    (r (inverseY (x j))) (Z (inverseY (x j))) heps hgpos hnpos hrj hZj]
  have hj' : x j^((a:ℤ)-1)*((gs j:ℝ)/(ns j:ℝ)/ε j)^((c:ℝ)-1)*
      (Z (inverseY (x j))/(ε j)^(5/4:ℝ))^D*(r (inverseY (x j))/(ε j)^(1/2:ℝ))^s ≤ K+1 := hj.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj'
    (rpow_pos_of_pos hgpos (-(2*(h₀:ℝ)+k-u₀+w-c-1))).le)
    (rpow_pos_of_pos heps ((5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2)).le

lemma cusp_endpoint_profile_sizes (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop) (M : ℝ) (hM : 0 < M) :
    ∀ᶠ j in atTop, 2 ≤ ns j ∧ M ≤ min (2*(gs j:ℝ)-1) ((ns j-1:ℕ):ℝ) := by
  have hnTop := cusp_count_tendsto gs ns hg hd
  have hgR := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  filter_upwards [hgR.eventually_ge_atTop (M+2),hnTop.eventually_ge_atTop (max 2 (M+1))] with j hgj hnj
  change M+2 ≤ (gs j:ℝ) at hgj
  have hn2 : 2 ≤ ns j := by exact_mod_cast ((le_max_left _ _).trans hnj : (2:ℝ) ≤ ns j)
  refine ⟨hn2,?_⟩
  rw [Nat.cast_sub (show 1 ≤ ns j by omega),Nat.cast_one]
  exact le_min (by linarith) (by linarith [(le_max_right _ _).trans hnj])

/-- U.2 for the original labelled volume weight, summing all exterior genus
and cusp allocations and keeping all physical carrier volume factors. The
constant precedes all cusp-dominated sequences and all physical boundaries
in the fixed box. -/
theorem actual_classified_weight_cusp_endpoint_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (h₀ k σ u₀ v₀ w c : ℕ) (p : Fin w → ℕ) (h a kC : Fin c → ℕ)
    (hc : c=1 ∨ c=2) (hp : ∀ i, 1 ≤ p i)
    (hgenus : (∑ i,h i)=h₀) (hCarrierSlots : (∑ i,kC i)=k)
    (hCarrier : ∀ i, Stable (h i) (a i+kC i)) (hSlots : (∑ i,p i)+u₀+2*v₀+2*σ=k)
    (hConnected : u₀+v₀+w+c≤k-σ+1) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let R : ℝ := 2*(h₀:ℝ)+k-u₀+w-c-1
    let B : ℝ := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    ∃ C : ℝ, 0 < C ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun j => (ns j:ℝ)/(gs j:ℝ)) atTop atTop → ∀ᶠ j in atTop,
      ∀ (Lc : ∀ i, Fin (capDegrees u₀ v₀ i) → ℝ) (Ls : ∀ i, Fin (p i) → ℝ) (L : ∀ i, Fin (kC i) → ℝ),
        (∀ i t, Lc i t ∈ Icc (0:ℝ) L₀) → (∀ i t, Ls i t ∈ Icc (0:ℝ) L₀) →
        (∀ i t, L i t ∈ Icc (0:ℝ) L₀) →
        let F := classifiedLabeledWeight P G h₀ k σ u₀ v₀ w c p h a kC (gs j) (ns j) Lc Ls L
        0 ≤ F ∧ F/(ns j:ℝ)^c ≤ C*(gs j:ℝ)^(-R)*(1-primitiveSaddleX (gs j) (ns j)/xCritical)^B := by
  dsimp only
  obtain ⟨C,M,hC,hM,hprofile⟩ := actual_classified_weight_fixed_profile P G h₀ k σ u₀ v₀ w c p h a kC
    hc hp hgenus hCarrierSlots hCarrier hSlots hConnected L₀ hL₀
  obtain ⟨K,hK,hbound⟩ := pattern_scale_cusp_endpoint_bound h₀ k σ u₀ v₀ w c (∑ i,a i)
  refine ⟨C*K,mul_pos hC hK,?_⟩
  intro gs ns hg hd
  have ha0 : ∀ᶠ j in atTop, (∑ i,a i) ≤ ns j := by
    filter_upwards [(cusp_count_tendsto gs ns hg hd).eventually_ge_atTop (∑ i,(a i:ℝ))] with j hj
    exact_mod_cast hj
  filter_upwards [hbound gs ns hg hd,cusp_endpoint_profile_sizes gs ns hg hd M hM,ha0,
    hg.eventually_ge_atTop (graphGenusThreshold h₀ k σ u₀ v₀ w c)] with j hj hsize haj hgj
  intro Lc Ls L hLc hLs hL
  let x := primitiveSaddleX (gs j) (ns j)
  have h := hprofile (gs j) (ns j) hgj haj hsize.2 Lc Ls L hLc hLs hL
  refine ⟨h.2.1,?_⟩
  calc
    _ ≤ C*((ns j:ℝ)*x^(((∑ i,a i:ℕ):ℤ)-1)*patternScale h₀ k σ u₀ v₀ w c (gs j) x/(ns j:ℝ)^c) := by
      rw [←mul_div_assoc]
      exact div_le_div_of_nonneg_right (h.2.2.trans_eq (by ring)) (pow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hj hC.le

/-- The endpoint powers for a connected carrier graph have the two lower
bounds used in U.1. A vanishing genus power has the single stable vertex
and degree-one cap data of the leading graph. -/
theorem cusp_carrier_endpoint_exponent_guards (h₀ k σ u₀ v₀ w c : ℕ)
    (hw : 1 ≤ w) (hσ : σ ≤ k) (hConnected : u₀+v₀+w+c≤k-σ+1) :
    let R : ℝ := 2*(h₀:ℝ)+k-u₀+w-c-1
    let B : ℝ := (5*(h₀:ℝ)+3*((k:ℝ)-u₀-c)-σ-v₀)/2
    2*(h₀:ℝ)+v₀+2*w+σ-2 ≤ R ∧ 0 ≤ R ∧
    (5/2:ℝ)*h₀+v₀+3*((w:ℝ)-1)/2+σ ≤ B ∧ 0 ≤ B ∧
    (R=0 ↔ h₀=0 ∧ v₀=0 ∧ σ=0 ∧ w=1 ∧ k=u₀+c) := by
  dsimp only
  have hcon : u₀+v₀+w+c+σ ≤ k+1 := by omega
  have hconR : (u₀:ℝ)+v₀+w+c+σ ≤ k+1 := by exact_mod_cast hcon
  have hwR : (1:ℝ) ≤ w := by exact_mod_cast hw
  have h0R : (0:ℝ) ≤ h₀ := by positivity
  have hvR : (0:ℝ) ≤ v₀ := by positivity
  have hσR : (0:ℝ) ≤ σ := by positivity
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  constructor
  · intro h
    have hZ : 2*(h₀:ℤ)+k-u₀+w-c-1=0 := by exact_mod_cast h
    omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
    push_cast
    ring

end WP.V5.Stage1.ClassifiedWeight
