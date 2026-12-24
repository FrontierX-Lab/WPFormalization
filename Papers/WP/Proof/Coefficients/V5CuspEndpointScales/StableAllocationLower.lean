import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.StableRootRemainingIndex
import Papers.WP.Proof.Coefficients.V5StableGenusGamma.Allocations

/-! Uniform positive coefficient mass for every actual stable genus allocation
at the selected cusp-dominated mother saddle. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace WP.V5.Stage1.CuspEndpoint
open Set Filter WP.Analysis WP.RandomGeometry
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.GraphCoefficient WP.V5.Stage1.StableGenusGamma
open scoped Topology BigOperators

private theorem clamped_prod_le_factor {w : ℕ} (v : Fin w → ℝ)
    (hv : ∀ i, 0 ≤ v i) (r : Fin w) : (∏ i, min 1 (v i)) ≤ v r := by
  classical
  rw [←Finset.prod_erase_mul Finset.univ (fun i => min 1 (v i)) (Finset.mem_univ r)]
  calc
    _ ≤ 1*min 1 (v r) := mul_le_mul_of_nonneg_right
      (Finset.prod_le_one₀ (fun i _ => le_min zero_le_one (hv i)) (fun _ _ => min_le_left _ _))
      (le_min zero_le_one (hv r))
    _ ≤ v r := by rw [one_mul]; exact min_le_right _ _

/-- For all stable allocations of the prescribed total genus, the literal
marked product has a uniform positive mass at the fixed inherited cusp
shift. The constant precedes every allocation and every source sequence. -/
theorem actual_stable_allocation_cusp_mass_ge (P : PsiTheory)
    {w : ℕ} (hw : 1 ≤ w) (p : Fin w → ℕ) (hp : ∀ i, 1 ≤ p i)
    (d a : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (gs ns : ℕ → ℕ), Tendsto gs atTop atTop →
      Tendsto (fun m => (ns m:ℝ)/(gs m:ℝ)) atTop atTop →
      ∀ᶠ m in atTop, ∀ u : Fin w → Fin (gs m-d+1), u ∈ stableGenusAllocations w (gs m-d) p →
        let x := primitiveSaddleX (gs m) (ns m)
        c*((1-x/xCritical)/Real.sqrt (gs m))*(∏ i, markedF P (u i) (p i) x) ≤
          PowerSeries.coeff (ns m-a) (∏ i, cuspSeries P (u i) (p i))*x^(ns m-a) := by
  classical
  choose b D x₀ hb hD hx₀ hx₀c hBand using
    (fun i : Fin w => actual_stable_marked_positive_centered_band P (p i) (hp i))
  let L : ℝ := 1+∑ i,D i
  have hL : 0 < L := zero_lt_one.trans_le (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => (hD i).le)))
  have hDL (i) : D i ≤ L := by
    have h := Finset.single_le_sum (f := D) (fun i _ => (hD i).le) (Finset.mem_univ i)
    dsimp only [L]
    linarith
  let δ : ℝ := 2*(d:ℝ)+2*(w:ℝ)-1-∑ i,(p i:ℝ)
  let R : ℝ := |(1:ℝ)-a|+4*|δ|+(w:ℝ)*L
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  choose q M hq hM hLocal using
    (fun i : Fin w => actual_stable_marked_local_mass_ge_on_window P (p i) (hp i) R hR)
  let b₀ := ∏ i,min 1 (b i)
  let q₀ := ∏ i,min 1 (q i)
  let C := 2*Real.sqrt (3:ℝ)
  let M₀ := max (1+∑ i,M i) ((2*R)^2)
  have hb₀ : 0 < b₀ := Finset.prod_pos (fun i _ => lt_min zero_lt_one (hb i))
  have hq₀ : 0 < q₀ := Finset.prod_pos (fun i _ => lt_min zero_lt_one (hq i))
  have hC : 0 < C := by dsimp only [C]; positivity
  have hM₀ (i) : M i ≤ M₀ := by
    have h := Finset.single_le_sum (f := M) (fun i _ => (hM i).le) (Finset.mem_univ i)
    exact (show M i ≤ 1+∑ i,M i by linarith).trans (le_max_left _ _)
  refine ⟨(q₀/C)*b₀,by positivity,?_⟩
  intro gs ns hg hd
  let x := fun m => primitiveSaddleX (gs m) (ns m)
  have hx := leading_parent_saddle_eventual_spec gs ns hg hd
  have hNear := parent_saddle_tendsto gs ns x hg hd hx
  have hScales := hNear.eventually endpoint_mark_band_scales
  have hBoxes : ∀ᶠ m in atTop, ∀ i, x m ∈ Ioo (x₀ i) xCritical := by
    apply Filter.eventually_all.mpr
    intro i
    have hi := (hNear.mono_right nhdsWithin_le_nhds).eventually (eventually_gt_nhds (hx₀c i))
    filter_upwards [hx,hi] with m hm hi
    exact ⟨hi,hm.1.2⟩
  have hGcast := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hg
  have hn := tendsto_natCast_atTop_iff.mp (cusp_count_tendsto gs ns hg hd)
  have hBig := hGcast.eventually_ge_atTop (max |1+δ| ((w:ℝ)*M₀))
  filter_upwards [hx,hScales,hBoxes,hBig,hg.eventually_ge_atTop (d+w+1),hn.eventually_ge_atTop a]
    with m hm hmScale hBox hmBig hmGen hmCusp
  intro u hu
  let H (i : Fin w) := (complexity (u i) (p i):ℝ)
  let E := euler Psi (x m)
  let Ψ := Psi (x m)
  let σ (i : Fin w) := Real.sqrt (H i*E)
  let ε := 1-x m/xCritical
  let scale := ε/Real.sqrt (gs m)
  obtain ⟨hx0,hxc,hε,hεsmall,hΨ₁,hΨ₂,hW₁,hW₂⟩ := hmScale
  have hStable (i) := ((mem_stableGenusAllocations _ _ _ _).mp hu).2 i
  have hHi (i) : 1 ≤ H i := by
    have h := hStable i
    have hh : 1 ≤ complexity (u i) (p i) := by unfold WP.Stable complexity at *; omega
    dsimp only [H]
    exact_mod_cast hh
  have hE : 0 ≤ E := mul_nonneg hx0.le (Psi_deriv_pos_interior _ ⟨hx0.le,hxc⟩).le
  have hΨ : 1 ≤ Ψ := by apply le_of_mul_le_mul_left _ hε; linarith
  have hSqrtE : 1 ≤ Real.sqrt E := by apply le_of_mul_le_mul_left _ hε; linarith
  have hΨhalf : Real.sqrt E/2 ≤ Ψ := by
    apply le_of_mul_le_mul_left _ hε
    have hA : ε*(Real.sqrt E/2) = (ε*Real.sqrt E)/2 := by ring
    rw [hA]
    linarith
  have hΨup : Ψ ≤ 4*Real.sqrt E := by
    apply le_of_mul_le_mul_left _ hε
    rw [mul_left_comm]
    linarith
  have hGpos : 0 < (gs m:ℝ) := by exact_mod_cast (show 0 < gs m by omega)
  have hScale : 0 < scale := div_pos hε (Real.sqrt_pos.mpr hGpos)
  have hReg (i : Fin w) : WP.Stable (u i) (p i) := hStable i
  choose J hJ hJmass using fun i => hBand i (u i) (hReg i) (x m) (hBox i)
  have hSum : (∑ i,H i) = 2*(gs m:ℝ)-1-δ := by
    dsimp only [H]
    rw [←Nat.cast_sum,allocation_complexity_sum _ _ _ _ hu]
    unfold totalComplexity
    rw [Nat.cast_sub (by omega : 2*w ≤ 2*(gs m-d)+∑ i,p i),Nat.cast_add,Nat.cast_mul,
      Nat.cast_sub (by omega : d ≤ gs m),Nat.cast_mul,Nat.cast_sum,Nat.cast_ofNat]
    dsimp only [δ]
    ring
  have hAbs : |1+δ| ≤ (gs m:ℝ) := (le_max_left _ _).trans hmBig
  have hTotalLow : (gs m:ℝ) ≤ ∑ i,H i := by rw [hSum]; linarith [(abs_le.mp hAbs).2]
  have hTotalHigh : (∑ i,H i) ≤ 3*(gs m:ℝ) := by rw [hSum]; linarith [(abs_le.mp hAbs).1]
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ H
    ⟨(⟨0,by omega⟩ : Fin w),Finset.mem_univ _⟩
  have hRbig : M₀ ≤ H r := by
    have hW : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
    apply le_of_mul_le_mul_left _ hW
    calc
      _ ≤ (gs m:ℝ) := (le_max_right _ _).trans hmBig
      _ ≤ ∑ i,H i := hTotalLow
      _ ≤ ∑ _i : Fin w,H r := Finset.sum_le_sum hr
      _ = _ := by simp
  have hRtop : H r ≤ 3*(gs m:ℝ) :=
    (Finset.single_le_sum (f := H) (fun i _ => zero_le_one.trans (hHi i)) (Finset.mem_univ r)).trans hTotalHigh
  have hSigmaMax (i) : σ i ≤ σ r := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (hr i (Finset.mem_univ i)) hE)
  have hSqrtHr : 1 ≤ Real.sqrt (H r) := by simpa using Real.sqrt_le_sqrt (hHi r)
  have hSigR : 1 ≤ σ r := by
    dsimp only [σ]; rw [Real.sqrt_mul (zero_le_one.trans (hHi r))]
    exact one_le_mul_of_one_le_of_one_le hSqrtHr hSqrtE
  have hSigRpos : 0 < σ r := zero_lt_one.trans_le hSigR
  have hRootRadius : R*σ r ≤ H r*Ψ := by
    have hr' : 2*R ≤ Real.sqrt (H r) := by
      apply (Real.le_sqrt (by positivity) (zero_le_one.trans (hHi r))).mpr
      exact (le_max_right _ _).trans hRbig
    have hS := Real.sq_sqrt (zero_le_one.trans (hHi r))
    dsimp only [σ]
    rw [Real.sqrt_mul (zero_le_one.trans (hHi r))]
    calc
      _ ≤ (Real.sqrt (H r)/2)*(Real.sqrt (H r)*Real.sqrt E) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (Real.sqrt (H r))^2*(Real.sqrt E/2) := by ring
      _ = H r*(Real.sqrt E/2) := by rw [hS]
      _ ≤ _ := mul_le_mul_of_nonneg_left hΨhalf (zero_le_one.trans (hHi r))
  have hPsiWidth : Ψ ≤ 4*σ r := hΨup.trans <| by
    dsimp only [σ]
    rw [Real.sqrt_mul (zero_le_one.trans (hHi r))]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (Real.sqrt_nonneg _) hSqrtHr) (by norm_num)
  have hSigmaScale : scale*σ r ≤ C := by
    have hh : ε*σ r ≤ C*Real.sqrt (gs m) := by
      dsimp only [σ,C]
      rw [Real.sqrt_mul (zero_le_one.trans (hHi r)),mul_left_comm]
      calc
        _ ≤ Real.sqrt (H r)*2 := mul_le_mul_of_nonneg_left hW₂ (Real.sqrt_nonneg _)
        _ ≤ Real.sqrt (3*(gs m:ℝ))*2 :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hRtop) (by norm_num)
        _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 3)]; ring
    dsimp only [scale]
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hGpos)).mpr hh
  have hRoot (t : Fin w → ℕ) (ht : ∀ i ≠ r,t i ∈ J i) :
      let n := ns m-a
      let k := ∑ i ∈ Finset.univ.erase r,t i
      k ≤ n ∧ (q₀/C)*scale ≤ cuspMass P (u r) (p r) (n-k) (x m) := by
    have hCenter := remaining_degree_in_root_window r H σ Ψ δ L (2*(gs m:ℝ)-1)
      (ns m) a hmCusp t hSum hm.2 hSigR (zero_le_one.trans hΨ) hPsiWidth hL.le hSigmaMax
      (fun i hi => (hJ i (t i) (ht i hi)).trans (mul_le_mul_of_nonneg_right (hDL i) (Real.sqrt_nonneg _)))
      hRootRadius
    dsimp only at hCenter ⊢
    have hReq : M r ≤ min (H r) (H r*Ψ) := by
      have hMh := (hM₀ r).trans hRbig
      exact le_min hMh (hMh.trans (le_mul_of_one_le_right (zero_le_one.trans (hHi r)) hΨ))
    have hLocalMass := hLocal r (u r) (x m) ⟨hx0,hxc⟩ hReq _ hCenter.2
    refine ⟨hCenter.1,?_⟩
    apply le_of_mul_le_mul_right _ hSigRpos
    calc
      _ = (q₀/C)*(scale*σ r) := by ring
      _ ≤ (q₀/C)*C := mul_le_mul_of_nonneg_left hSigmaScale (div_nonneg hq₀.le hC.le)
      _ = q₀ := div_mul_cancel₀ _ hC.ne'
      _ ≤ q r := clamped_prod_le_factor q (fun i => (hq i).le) r
      _ ≤ _ := by simpa only [mul_comm] using hLocalMass
  let S := Finset.univ.erase r
  let v (i : Fin w) := ∑ j ∈ J i,cuspMass P (u i) (p i) j (x m)
  have hV : b₀ ≤ ∏ i ∈ S,v i := by
    dsimp only [b₀]
    rw [←Finset.prod_erase_mul Finset.univ (fun i => min 1 (b i)) (Finset.mem_univ r)]
    calc
      _ ≤ (∏ i ∈ S,min 1 (b i))*1 := mul_le_mul_of_nonneg_left (min_le_left _ _)
        (Finset.prod_nonneg (fun i _ => le_min zero_le_one (hb i).le))
      _ = _ := mul_one _
      _ ≤ _ := Finset.prod_le_prod₀ (fun i _ => le_min zero_le_one (hb i).le)
        (fun i _ => (min_le_right _ _).trans (hJmass i))
  have hFull := actual_stable_cusp_coefficient_of_complement_windows P
    (fun i => (u i).val) p hp r J (x m) ⟨hx0,hxc⟩ (ns m-a) ((q₀/C)*scale) hRoot
  let F := ∏ i,markedF P (u i) (p i) (x m)
  have hF : 0 ≤ F := Finset.prod_nonneg
    (fun i _ => (marked_real_positive P (u i) (p i) (hp i) (x m) ⟨hx0,hxc⟩).le)
  change (q₀/C)*b₀*scale*F ≤ PowerSeries.coeff (ns m-a)
    (∏ i,cuspSeries P (u i) (p i))*(x m)^(ns m-a)
  calc
    _ = (q₀/C)*scale*b₀*F := by ring
    _ ≤ (q₀/C)*scale*(∏ i ∈ S,v i)*F := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV (mul_nonneg (div_nonneg hq₀.le hC.le) hScale.le)) hF
    _ ≤ _ := hFull

end WP.V5.Stage1.CuspEndpoint
