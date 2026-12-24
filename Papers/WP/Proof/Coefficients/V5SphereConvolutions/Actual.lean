import Papers.WP.Proof.Coefficients.V5SphereConvolutions.Products
import Papers.WP.Proof.Coefficients.V5SphereConvolutions.ActualTails
import Papers.WP.Proof.Local.SphereFamilyEndpoint.Cap

/-! Actual U.5 coefficients, with the complete original WP cap series and
critical values. No large-genus stable-root formula is applied at genus0. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
universe u v
namespace WP.V5.Stage1.SphereCap
open Set Filter WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.BoundaryGraph WP.V5.Stage1.FixedGenusTails WP.V5.Stage1.CapProductTails
open WP.V5.Local.SphereFamily
open scoped _root_.Topology BigOperators Classical

def weightedBoundary (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (L : Fin p→ℝ) : PowerSeries ℝ :=
  PowerSeries.rescale WP.xCritical (boundarySeries P G 0 p L)

theorem weightedBoundary_coeff (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (L : Fin p→ℝ) (j : ℕ) :
    PowerSeries.coeff j (weightedBoundary P G p L)=boundaryCoefficient P G 0 p L j*WP.xCritical^j := by
  simp only [weightedBoundary,PowerSeries.coeff_rescale,boundarySeries,PowerSeries.coeff_mk]
  ring

theorem weightedBoundary_mass (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (L : Fin p→ℝ) :
    seriesMass (weightedBoundary P G p L)=singleBoundaryValue P G 0 p L WP.xCritical := by
  apply tsum_congr
  exact weightedBoundary_coeff P G p L

theorem weightedBoundary_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (p : ℕ) (hp : 1 ≤ p) (β : ℝ) (hexp : (p:ℝ)-7/2 ≤ β)
    (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃C : ℝ,0 < C ∧ ∀L : Fin p→ℝ,(∀i,L i∈Icc (0:ℝ) L0) → ∀j,
      0 ≤ PowerSeries.coeff j (weightedBoundary P G p L) ∧
        PowerSeries.coeff j (weightedBoundary P G p L) ≤ C*powerTail β j := by
  obtain ⟨C,hC,hb⟩ := bounded_boundary_critical_coefficients P G 0 p hp L0 hL0
  refine ⟨C,hC,?_⟩
  intro L hL j
  rw [weightedBoundary_coeff]
  have hh := hb L hL j
  refine ⟨hh.1,hh.2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  have he : (5*((0:ℕ):ℝ)-5)/2+p-1=(p:ℝ)-7/2 := by ring
  rw [he]
  exact Real.rpow_le_rpow_of_exponent_le (by have hj := Nat.cast_nonneg (α:=ℝ) j;linarith) hexp

theorem weighted_product_coeff {ι : Type*} (s : Finset ι) (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u,v} P) (p : ι→ℕ) (L : ∀i,Fin (p i)→ℝ) (j : ℕ) :
    PowerSeries.coeff j (∏i∈s,weightedBoundary P G (p i) (L i))=
      PowerSeries.coeff j (∏i∈s,boundarySeries P G 0 (p i) (L i))*WP.xCritical^j := by
  dsimp only [weightedBoundary]
  rw [←map_prod,PowerSeries.coeff_rescale]
  ring

theorem cancel_common_scale (a b r w : ℝ) (hr : r≠0) (hw : w≠0) :
    (a*r/w)/(b*r/w)=a/b := by
  simpa only [mul_div_assoc] using mul_div_mul_right a b (div_ne_zero hr hw)

/-- First source U.5, including every physical cap coefficient and the
actual literal K_xc values. This selects each possible large cap once. -/
theorem actual_degree_one_convolution (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (L : Fin b→ℝ) (hL : ∀i,L i∈Icc (0:ℝ) L0) :
    Tendsto (fun j : ℕ => PowerSeries.coeff j (∏i : Fin b,boundarySeries P G 0 1 (fun _ => L i))/
      realCoeff (iteratedDeriv 1 (Phi P 0)) j) atTop
      (𝓝 (∑i : Fin b,WP.boundaryFactor WP.y₀ (L i)*
        ∏r∈Finset.univ.erase i,(planarCapSeries P G (L r) WP.xCritical).re)) := by
  obtain ⟨B,hB,hbase,hactual⟩ := actual_planar_boundary_tails P G
  let C := B/WP.xCritical
  have hC : 0 < C := div_pos hB WP.Analysis.xCritical_pos_parameter
  let F : Fin b→PowerSeries ℝ := fun i => weightedBoundary P G 1 (fun _ => L i)
  obtain ⟨D,hD,hbd⟩ := weightedBoundary_box_bound P G 1 (by omega) (-5/2) (by norm_num) L0 hL0
  have hF : ∀i∈(Finset.univ:Finset (Fin b)),∃D : ℝ,0 < D ∧ ∀j,
      0 ≤ PowerSeries.coeff j (F i) ∧ PowerSeries.coeff j (F i) ≤ D*powerTail (-5/2) j := by
    intro i _
    exact ⟨D,hD,hbd (fun _ => L i) (fun _ => hL i)⟩
  have htF (i : Fin b) (_hi : i∈(Finset.univ:Finset (Fin b))) :
      Tendsto (fun j => PowerSeries.coeff j (F i)/powerTail (-5/2) j) atTop
        (𝓝 (C*WP.boundaryFactor WP.y₀ (L i))) := by
    have ht := hactual 1 (by omega) (by omega) L0 hL0 (fun _ => L i) (fun _ => hL i)
    norm_num only [Nat.cast_one,Fin.prod_univ_one,pow_one,show (1:ℝ)-7/2=(-5/2) by ring] at ht
    rw [show -(5/2:ℝ)=(-5/2:ℝ) by ring] at ht
    simpa only [F,weightedBoundary_coeff,C] using ht
  have hnum := finite_product_tail_limit Finset.univ (-5/2) (by norm_num) F
    (fun i => C*WP.boundaryFactor WP.y₀ (L i)) hF htF
  have hden0 := hbase 1
  norm_num only [Nat.cast_zero,Nat.cast_one,zero_mul,zero_sub,pow_one] at hden0
  rw [show -(5/2:ℝ)=(-5/2:ℝ) by ring] at hden0
  have hden : Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 1 (Phi P 0)) j*WP.xCritical^j/
      powerTail (-5/2) j) atTop (𝓝 C) := by
    simpa only [powerTail,Real.rpow_eq_pow,C] using hden0
  have hmass (i : Fin b) : seriesMass (F i)=(planarCapSeries P G (L i) WP.xCritical).re := by
    rw [weightedBoundary_mass,actual_single_cap_is_planar_closed P G (L i) WP.xCritical
      (hL i).1 ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩]
  simp_rw [hmass] at hnum
  simp only [mul_assoc,←Finset.mul_sum] at hnum
  have hratio := hnum.div hden hC.ne'
  rw [mul_div_cancel_left₀ _ hC.ne'] at hratio
  apply hratio.congr
  intro j
  dsimp only [Pi.div_apply]
  rw [show (∏i : Fin b,F i)=∏i : Fin b,weightedBoundary P G 1 (fun _ => L i) from rfl,
    weighted_product_coeff]
  have hx : WP.xCritical^j ≠ 0 := (pow_pos WP.Analysis.xCritical_pos_parameter _).ne'
  have hw := (powerTail_pos (-5/2) j).ne'
  exact cancel_common_scale _ _ _ _ hx hw
theorem faster_power_ratio :
    Tendsto (fun n : ℕ => powerTail (-5/2) n/powerTail (-3/2) n) atTop (𝓝 0) := by
  have he (n : ℕ) : powerTail (-5/2) n/powerTail (-3/2) n=((n:ℝ)+1)⁻¹ := by
    dsimp only [powerTail]
    rw [← Real.rpow_sub (by positivity : (0:ℝ)<(n:ℝ)+1)]
    rw [show (-5/2:ℝ)-(-3/2)=(-1:ℝ) by ring,Real.rpow_neg_one]
  simpa only [he] using WP.V5.Stage1.FixedGenusMarked.inverse_succ_tendsto_zero

/-- The second source U.5: the true two-boundary factor is the sole
large-degree contribution. Every degree-one cap remains at its FULL K_xc
value; no cap coefficient is truncated away. -/
theorem actual_two_boundary_convolution (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (b : ℕ) (L0 : ℝ) (hL0 : 0 ≤ L0) (L2 : Fin 2→ℝ) (hL2 : ∀i,L2 i∈Icc (0:ℝ) L0)
    (L : Fin b→ℝ) (hL : ∀i,L i∈Icc (0:ℝ) L0) :
    Tendsto (fun j : ℕ => PowerSeries.coeff j
      (boundarySeries P G 0 2 L2*(∏i : Fin b,boundarySeries P G 0 1 (fun _ => L i)))/
        realCoeff (iteratedDeriv 2 (Phi P 0)) j) atTop
      (𝓝 ((∏i : Fin 2,WP.boundaryFactor WP.y₀ (L2 i))*
        ∏i : Fin b,(planarCapSeries P G (L i) WP.xCritical).re)) := by
  obtain ⟨B0,hB0,hbase,hactual⟩ := actual_planar_boundary_tails P G
  let C := B0/WP.xCritical^2
  have hC : 0 < C := div_pos hB0 (pow_pos WP.Analysis.xCritical_pos_parameter _)
  let A := weightedBoundary P G 2 L2
  let F : Fin b→PowerSeries ℝ := fun i => weightedBoundary P G 1 (fun _ => L i)
  let B := ∏i : Fin b,F i
  obtain ⟨Ca,hCa,hba⟩ := weightedBoundary_box_bound P G 2 (by omega) (-3/2) (by norm_num) L0 hL0
  obtain ⟨Cf,hCf,hbf⟩ := weightedBoundary_box_bound P G 1 (by omega) (-5/2) (by norm_num) L0 hL0
  have hF : ∀i∈(Finset.univ:Finset (Fin b)),∃D : ℝ,0 < D ∧ ∀j,
      0 ≤ PowerSeries.coeff j (F i) ∧ PowerSeries.coeff j (F i) ≤ D*powerTail (-5/2) j :=
    fun i _ => ⟨Cf,hCf,hbf (fun _ => L i) (fun _ => hL i)⟩
  obtain ⟨Cb,hCb,hb⟩ := bounded_product Finset.univ (-5/2) (by norm_num) F hF
  have hb3 (j : ℕ) : 0 ≤ PowerSeries.coeff j B ∧
      PowerSeries.coeff j B ≤ Cb*powerTail (-3/2) j := by
    refine ⟨(hb j).1,(hb j).2.trans (mul_le_mul_of_nonneg_left ?_ hCb.le)⟩
    exact Real.rpow_le_rpow_of_exponent_le (by have hj := Nat.cast_nonneg (α:=ℝ) j;linarith) (by norm_num)
  have hta : Tendsto (fun j => PowerSeries.coeff j A/powerTail (-3/2) j) atTop
      (𝓝 (C*∏i : Fin 2,WP.boundaryFactor WP.y₀ (L2 i))) := by
    have ht := hactual 2 (by omega) (by omega) L0 hL0 L2 hL2
    norm_num only [Nat.cast_ofNat,show (2:ℝ)-7/2=(-3/2) by ring] at ht
    rw [show -(3/2:ℝ)=(-3/2:ℝ) by ring] at ht
    simpa only [A,weightedBoundary_coeff,C] using ht
  have htb : Tendsto (fun j => PowerSeries.coeff j B/powerTail (-3/2) j) atTop (𝓝 0) := by
    have hlim := faster_power_ratio.const_mul Cb
    simp only [mul_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall (fun j => div_nonneg (hb j).1 (powerTail_pos _ _).le))
      (Eventually.of_forall (fun j => ?_)) hlim
    calc
      _ ≤ (Cb*powerTail (-5/2) j)/powerTail (-3/2) j :=
        div_le_div_of_nonneg_right (hb j).2 (powerTail_pos _ _).le
      _ = _ := by ring
  have ht := convolution_tail_limit (-3/2) (by norm_num)
    (fun j => PowerSeries.coeff j A) (fun j => PowerSeries.coeff j B) Ca Cb
    (C*∏i : Fin 2,WP.boundaryFactor WP.y₀ (L2 i)) 0 hCa hCb (hba L2 hL2) hb3 hta htb
  have hmass : seriesMass B=∏i : Fin b,(planarCapSeries P G (L i) WP.xCritical).re := by
    rw [seriesMass_prod Finset.univ (-5/2) (by norm_num) F hF]
    apply Finset.prod_congr rfl
    intro i _
    exact (weightedBoundary_mass P G 1 (fun _ => L i)).trans
      (actual_single_cap_is_planar_closed P G (L i) WP.xCritical (hL i).1
        ⟨WP.Analysis.xCritical_pos_parameter.le,le_rfl⟩)
  change Tendsto _ _ (𝓝 ((C*∏i : Fin 2,WP.boundaryFactor WP.y₀ (L2 i))*seriesMass B+
    0*seriesMass A)) at ht
  rw [hmass,zero_mul,add_zero] at ht
  have hden0 := hbase 2
  norm_num only [Nat.cast_zero,Nat.cast_ofNat,zero_mul,zero_sub] at hden0
  rw [show -(3/2:ℝ)=(-3/2:ℝ) by ring] at hden0
  have hden : Tendsto (fun j : ℕ => realCoeff (iteratedDeriv 2 (Phi P 0)) j*WP.xCritical^j/
      powerTail (-3/2) j) atTop (𝓝 C) := by
    simpa only [powerTail,Real.rpow_eq_pow,C] using hden0
  have hnum : Tendsto (fun j => PowerSeries.coeff j (A*B)/powerTail (-3/2) j) atTop
      (𝓝 ((C*∏i : Fin 2,WP.boundaryFactor WP.y₀ (L2 i))*
        ∏i : Fin b,(planarCapSeries P G (L i) WP.xCritical).re)) := by
    apply ht.congr
    intro j
    rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hr := hnum.div hden hC.ne'
  rw [mul_assoc,mul_div_cancel_left₀ _ hC.ne'] at hr
  apply hr.congr
  intro j
  dsimp only [Pi.div_apply]
  have he : PowerSeries.coeff j (A*B)=PowerSeries.coeff j
      (boundarySeries P G 0 2 L2*(∏i : Fin b,boundarySeries P G 0 1 (fun _ => L i)))*WP.xCritical^j := by
    dsimp only [A,B,F,weightedBoundary]
    rw [←map_prod,←map_mul,PowerSeries.coeff_rescale]
    ring
  rw [he]
  have hx : WP.xCritical^j ≠ 0 := (pow_pos WP.Analysis.xCritical_pos_parameter _).ne'
  have hw := (powerTail_pos (-3/2) j).ne'
  exact cancel_common_scale _ _ _ _ hx hw
/-- Uniform bounded-box domination for both original U.5 normalizations.
N and C are selected BEFORE every physical boundary vector. This is a true
coefficient ratio bound; no global-genus or growing-boundary assertion. -/
theorem actual_unstable_product_box_bound (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (q : ℕ) (_hq : 1 ≤ q) (hq2 : q ≤ 2) (b : ℕ) (p : Fin b→ℕ)
    (hp : ∀i,1 ≤ p i) (hpq : ∀i,p i ≤ q) (L0 : ℝ) (hL0 : 0 ≤ L0) :
    ∃ C : ℝ,0 < C ∧ ∃N : ℕ,∀j : ℕ,N ≤ j →
      ∀L : ∀i,Fin (p i)→ℝ,(∀i t,L i t∈Icc (0:ℝ) L0) →
        |PowerSeries.coeff j (∏i,boundarySeries P G 0 (p i) (L i))/
          realCoeff (iteratedDeriv q (Phi P 0)) j| ≤ C := by
  let β : ℝ := (q:ℝ)-7/2
  have hβ : β < -1 := by
    have hh : (q:ℝ) ≤ 2 := by exact_mod_cast hq2
    dsimp only [β]
    linarith
  obtain ⟨D,hD,hb⟩ := actual_cap_product_decay P G b p hp β hβ
    (fun i => by
      have hh : (p i:ℝ) ≤ q := by exact_mod_cast hpq i
      dsimp only [β]
      norm_num
      linarith) L0 hL0
  obtain ⟨B,hB,hbase⟩ := numerical_all_markings_common_constant P G 0
  let C0 := B/WP.xCritical^q
  have hC0 : 0 < C0 := div_pos hB (pow_pos WP.Analysis.xCritical_pos_parameter _)
  have hden0 := hbase q
  have he : (5*((0:ℕ):ℝ)-5)/2+q-1=β := by dsimp only [β];ring
  rw [he] at hden0
  have hden : Tendsto (fun j : ℕ => realCoeff (iteratedDeriv q (Phi P 0)) j*WP.xCritical^j/
      powerTail β j) atTop (𝓝 C0) := by
    simpa only [powerTail,Real.rpow_eq_pow,C0] using hden0
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hden.eventually (lt_mem_nhds (half_lt_self hC0)))
  refine ⟨D/(C0/2),div_pos hD (half_pos hC0),N,?_⟩
  intro j hj L hL
  have hdenLower := hN j hj
  have hdenPos : 0 < realCoeff (iteratedDeriv q (Phi P 0)) j*WP.xCritical^j/powerTail β j :=
    (half_pos hC0).trans hdenLower
  have hx : WP.xCritical^j ≠ 0 := (pow_pos WP.Analysis.xCritical_pos_parameter _).ne'
  have hw := (powerTail_pos β j).ne'
  rw [←cancel_common_scale _ _ (WP.xCritical^j) (powerTail β j) hx hw]
  have hn0 : 0 ≤ PowerSeries.coeff j (∏i,boundarySeries P G 0 (p i) (L i))*WP.xCritical^j/
      powerTail β j := div_nonneg (hb L hL j).1 (powerTail_pos _ _).le
  rw [abs_of_nonneg (div_nonneg hn0 hdenPos.le)]
  apply (div_le_iff₀ hdenPos).mpr
  have hnD : PowerSeries.coeff j (∏i,boundarySeries P G 0 (p i) (L i))*WP.xCritical^j/
      powerTail β j ≤ D := (div_le_iff₀ (powerTail_pos β j)).mpr (hb L hL j).2
  apply hnD.trans
  have hh := mul_le_mul_of_nonneg_left hdenLower.le (div_pos hD (half_pos hC0)).le
  rw [div_mul_cancel₀ _ (half_pos hC0).ne'] at hh
  exact hh
end WP.V5.Stage1.SphereCap
