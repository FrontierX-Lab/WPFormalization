import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.StableLimit
import Papers.WP.Proof.Coefficients.V5FixedGenusConvolution.EndpointProduct
import Papers.WP.Proof.Coefficients.V5FixedGenusTails.LiteralPowers

/-! The actual mixed critical coefficient factorization of Appendix U.2. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open Filter Finset Real Set WP.V5.Stage1.CapProductTails
open scoped Topology BigOperators Classical

universe u v
namespace WP.V5.FixedGenusConvolution
open WP WP.External WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.ActualBoundaryGraph

private lemma critical_coeff_prod_limit {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (F : ι → PowerSeries ℝ) (r : ℝ) (a C L : ι → ℝ)
    (ha : ∀ i ∈ s, a i=(1/2:ℝ) ∨ 1≤a i) (hC : ∀ i ∈ s, 0<C i)
    (hF : ∀ i ∈ s, ∀ n, 0 ≤ PowerSeries.coeff n (F i)*r^n ∧
      PowerSeries.coeff n (F i)*r^n ≤ C i*powerTail (a i-1) n)
    (hL : ∀ i ∈ s, Tendsto (fun n => PowerSeries.coeff n (F i)*r^n/powerTail (a i-1) n)
      atTop (𝓝 (L i))) :
    Tendsto (fun n => PowerSeries.coeff n (∏ i ∈ s, F i)*r^n / powerTail ((∑ i ∈ s,a i)-1) n)
      atTop (𝓝 ((∏ i ∈ s, L i*Gamma (a i))/Gamma (∑ i ∈ s, a i))) := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.not_nonempty_empty hs)
  | @insert i s hi ih =>
    let tailExponent := ∑ j ∈ s, a j
    have hpos (j) (hj : j ∈ insert i s) : 0 < a j := by rcases ha j hj with h | h <;> linarith
    have hi0 := hpos i (mem_insert_self i s)
    by_cases hsn : s.Nonempty
    · have hCs j hj := hC j (mem_insert_of_mem hj)
      have haS j hj := ha j (mem_insert_of_mem hj)
      have hFS j hj := hF j (mem_insert_of_mem hj)
      have hLS j hj := hL j (mem_insert_of_mem hj)
      have hcls := stable_exponent_sum_class s hsn a haS
      have htailpos : 0 < tailExponent := by rcases hcls with h | h <;> dsimp only [tailExponent] <;> linarith
      have htail := ih hsn haS hCs hFS hLS
      have hbound := critical_coeff_prod_bound s hsn F r a C haS hCs hFS
      let D := (8:ℝ)^s.card*(∏j∈s,C j)
      have hD : 0 ≤ D := mul_nonneg (by positivity) (prod_nonneg (fun j hj => (hCs j hj).le))
      have hgb (n : ℕ) : |PowerSeries.coeff n (∏ j∈s,F j)*r^n| ≤ D*powerTail (tailExponent-1) n := by
        rw [abs_of_nonneg (hbound n).1]
        exact (hbound n).2
      have ht := stable_convolution_limit (a i) tailExponent (L i)
        ((∏j∈s,L j*Gamma (a j))/Gamma tailExponent) D
        (fun n => PowerSeries.coeff n (F i)*r^n) (fun n => PowerSeries.coeff n (∏j∈s,F j)*r^n)
        (ha i (mem_insert_self i s)) hcls hD hgb (hL i (mem_insert_self i s)) htail
      have he : L i * ((∏j∈s,L j*Gamma (a j))/Gamma tailExponent) *
          (Gamma (a i)*Gamma tailExponent/Gamma (a i+tailExponent)) =
          (L i*Gamma (a i)*(∏j∈s,L j*Gamma (a j)))/Gamma (a i+tailExponent) := by
        field_simp [(Gamma_pos_of_pos htailpos).ne']
      rw [he] at ht
      rw [prod_insert hi,sum_insert hi,prod_insert hi]
      exact ht.congr (fun n => by rw [critical_coeff_mul])
    · have hempty : s = ∅ := not_nonempty_iff_eq_empty.mp hsn
      subst s
      simp only [Finset.insert_empty,Finset.prod_singleton,Finset.sum_singleton]
      rw [mul_div_cancel_right₀ _ (Gamma_pos_of_pos hi0).ne']
      exact hL i (mem_insert_self i ∅)

private lemma actual_unstable_cap_endpoint_pos (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (hp : 1 ≤ p) (hp2 : p ≤ 2) (L₀ : ℝ) (hL₀ : 0 ≤ L₀)
    (L : Fin p → ℝ) (hL : ∀ i, L i ∈ Icc (0:ℝ) L₀) :
    0 < singleBoundaryValue P G 0 p L xCritical := by
  have hx := Analysis.xCritical_pos_parameter
  have h := WP.V5.Stage1.FixedGenusTails.planar_bounded_boundary_critical_summable P G p hp hp2 L₀ hL₀ L hL
  have hf (j : ℕ) := boundary_coefficient_sandwich P G 0 p hp L (fun i => (hL i).1) j
  have hs : Stable 0 (p+3) := by unfold Stable; omega
  have hv := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 (p+3) hs (by omega)
  have hc : 0 < realCoeff (iteratedDeriv p (Phi P 0)) 3 := by
    rw [cusp_coefficient_geometric P G 0 p 3 hs]
    exact div_pos hv (by positivity)
  exact (mul_pos (hc.trans_le (hf 3).2.1) (pow_pos hx 3)).trans_le
    (h.le_tsum 3 (fun j _ => mul_nonneg (hf j).1 (pow_pos hx j).le))

/-- Original fixed-genus stable boundary factors and unstable planar caps.
The exact critical asymptotic holds at every physical length vector in
the box, with a common all-index power bound on the entire box. The
normalizing exponent is the sum of the original positive stable exponents. -/
theorem actual_mixed_boundary_product_critical_limit (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    {b t : ℕ} (hb : 0 < b) (g p : Fin b → ℕ) (hs : ∀ i, Stable (g i) (p i)) (hp : ∀ i, 1 ≤ p i)
    (q : Fin t → ℕ) (hq : ∀ i, 1 ≤ q i) (hq2 : ∀ i, q i ≤ 2) (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    let a := fun i => (5*(g i:ℝ)-5)/2+p i
    let A := ∑ i, a i
    0 < A ∧ ∃ B : Fin b → ℝ, (∀ i, 0 < B i) ∧ ∃ M : ℝ, 0 < M ∧
      ∀ (L : ∀ i, Fin (p i) → ℝ) (K : ∀ i, Fin (q i) → ℝ),
        (∀ i j, L i j ∈ Icc (0:ℝ) L₀) → (∀ i j, K i j ∈ Icc (0:ℝ) L₀) →
        let F := (∏ i, boundarySeries P G (g i) (p i) (L i))*capProductSeries P G t q K
        let limit := ((∏ i, ((∏ j, boundaryFactor y₀ (L i j))*(B i/xCritical^(p i)))*Gamma (a i))/Gamma A) *
          (∏ i, singleBoundaryValue P G 0 (q i) (K i) xCritical)
        (∀ n : ℕ, 0 ≤ PowerSeries.coeff n F*xCritical^n ∧
          PowerSeries.coeff n F*xCritical^n ≤ M*powerTail (A-1) n) ∧ 0 < limit ∧
        Tendsto (fun n : ℕ => PowerSeries.coeff n F*xCritical^n / (n:ℝ)^(A-1)) atTop (𝓝 limit) := by
  dsimp only
  let a := fun i => (5*(g i:ℝ)-5)/2+p i
  let A := ∑ i, a i
  have hn : (univ : Finset (Fin b)).Nonempty := ⟨⟨0,hb⟩,mem_univ _⟩
  have hclass (i : Fin b) := actual_stable_exponent_class (g i) (p i) (hs i) (hp i)
  have hAclass : A = (1/2:ℝ) ∨ 1 ≤ A := stable_exponent_sum_class univ hn a (fun i _ => hclass i)
  have hAp : 0 < A := by rcases hAclass with h | h <;> linarith
  have hap (i : Fin b) : 0 < a i := by rcases hclass i with h | h <;> change 0 < (5*(g i:ℝ)-5)/2+p i <;> linarith
  let q₀ : Fin 0 → ℕ := Fin.elim0
  let K₀ : ∀ i, Fin (q₀ i) → ℝ := fun i => Fin.elim0 i
  have hsingle (i : Fin b) := actual_single_stable_cap_endpoint_limit P G (g i) (p i) (hs i) (hp i)
    0 q₀ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) L₀ hL₀
  choose B hB hL using hsingle
  have hbound (i : Fin b) :=
    WP.V5.Stage1.FixedGenusTails.bounded_boundary_critical_coefficients P G (g i) (p i) (hp i) L₀ hL₀
  choose C hC hFS using hbound
  obtain ⟨M,hM,hMbound⟩ := actual_mixed_boundary_product_critical_bound P G hb g p hs hp q hq hq2 L₀ hL₀
  refine ⟨hAp,B,hB,M,hM,?_⟩
  intro L K hbox hK
  refine ⟨?_,?_,?_⟩
  · simpa only [capProductSeries,powerTail,Real.rpow_eq_pow] using hMbound L K hbox hK
  · exact mul_pos (div_pos (prod_pos (fun i _ => mul_pos
      (mul_pos (prod_pos (fun j _ => boundaryFactor_pos y₀ (L i j)))
        (div_pos (hB i) (pow_pos Analysis.xCritical_pos_parameter _))) (Gamma_pos_of_pos (hap i))))
      (Gamma_pos_of_pos hAp))
      (prod_pos (fun i _ => actual_unstable_cap_endpoint_pos P G (q i) (hq i) (hq2 i) L₀ hL₀ (K i) (hK i)))
  let F := fun i => boundarySeries P G (g i) (p i) (L i)
  let Lc := fun i => (∏ j, boundaryFactor y₀ (L i j))*(B i/xCritical^(p i))
  have hLoc (i : Fin b) : Tendsto (fun n => PowerSeries.coeff n (F i)*xCritical^n/powerTail (a i-1) n)
      atTop (𝓝 (Lc i)) := by
    have hh := hL i (L i) K₀ (hbox i) (fun i => Fin.elim0 i)
    have hprod : capProductValue P G 0 q₀ K₀ xCritical = 1 := by
      rw [actual_unstable_cap_endpoint_product P G 0 q₀ (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) L₀ hL₀ K₀ (fun i => Fin.elim0 i)]
      exact Fin.prod_univ_zero _
    simpa only [F,Lc,a,hprod,mul_one,capProductSeries,Fin.prod_univ_zero] using hh
  have hAb : A-1 = -(1/2:ℝ) ∨ 0 ≤ A-1 := by
    rcases hAclass with h | h
    · left; linarith
    · right; linarith
  have hlim := critical_coeff_prod_limit univ hn F xCritical a C Lc
    (fun i _ => hclass i) (fun i _ => hC i)
    (fun i _ => by simpa only [F,a,powerTail,Real.rpow_eq_pow,boundarySeries,PowerSeries.coeff_mk] using hFS i (L i) (hbox i))
    (fun i _ => hLoc i)
  obtain ⟨E,hE,hES⟩ := actual_stable_boundary_product_critical_bound P G hb g p hs hp L₀ hL₀
  obtain ⟨D,hD,hDS⟩ := cap_product_real_majorant P G t q hq hq2 L₀ hL₀
  have ht := stable_unstable_convolution_limit (A-1) E D _
    (fun n => PowerSeries.coeff n (∏ i,F i)*xCritical^n)
    (fun n => PowerSeries.coeff n (capProductSeries P G t q K)*xCritical^n)
    hAb hE.le hD.le (by simpa only [F,A,a,powerTail,Real.rpow_eq_pow] using hES L hbox)
    (hDS K hK xCritical ⟨Analysis.xCritical_pos_parameter.le,le_rfl⟩) hlim
  have he : (∑' n : ℕ, PowerSeries.coeff n (capProductSeries P G t q K)*xCritical^n) =
      ∏ i, singleBoundaryValue P G 0 (q i) (K i) xCritical :=
    actual_unstable_cap_endpoint_product P G t q hq hq2 L₀ hL₀ K hK
  rw [he] at ht
  let Ffull := (∏ i, F i) * capProductSeries P G t q K
  let c := ((∏ i, Lc i*Gamma (a i))/Gamma A) * (∏ i, singleBoundaryValue P G 0 (q i) (K i) xCritical)
  have hnorm : Tendsto (fun n => PowerSeries.coeff n Ffull*xCritical^n/powerTail (A-1) n) atTop (𝓝 c) := by
    apply ht.congr
    intro n
    dsimp only [Ffull]
    rw [critical_coeff_mul]
  have hh := hnorm.mul (WP.V5.Stage1.FixedGenusTails.successor_index_power_ratio (A-1))
  simp only [mul_one] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  change PowerSeries.coeff n Ffull*xCritical^n/powerTail (A-1) n * (((n:ℝ)+1)/(n:ℝ))^(A-1) = _
  rw [div_rpow (by positivity) hnpos.le]
  change (PowerSeries.coeff n Ffull*xCritical^n/((n:ℝ)+1)^(A-1)) *
    (((n:ℝ)+1)^(A-1)/(n:ℝ)^(A-1)) = PowerSeries.coeff n Ffull*xCritical^n/(n:ℝ)^(A-1)
  exact div_mul_div_cancel₀ (rpow_pos_of_pos (show (0:ℝ) < (n:ℝ)+1 by positivity) (A-1)).ne'

end WP.V5.FixedGenusConvolution
