import Papers.WP.Proof.Coefficients.V5SphereConvolutions.Convolution
import Papers.WP.Proof.Coefficients.V5CapProductTails.Products

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.SphereCap
open Filter Finset WP.V5.Stage1.CapProductTails
open scoped _root_.Topology BigOperators Classical

def seriesMass (F : PowerSeries ℝ) : ℝ := ∑'j,PowerSeries.coeff j F

theorem coefficients_summable (β : ℝ) (hβ : β < -1) (F : PowerSeries ℝ)
    (C : ℝ) (hF : ∀j,0 ≤ PowerSeries.coeff j F ∧ PowerSeries.coeff j F ≤ C*powerTail β j) :
    Summable (fun j => PowerSeries.coeff j F) :=
  (powerTail_summable β hβ).mul_left C |>.of_nonneg_of_le (fun j => (hF j).1) (fun j => (hF j).2)

theorem seriesMass_mul (A B : PowerSeries ℝ)
    (hA : Summable (fun j => ‖PowerSeries.coeff j A‖))
    (hB : Summable (fun j => ‖PowerSeries.coeff j B‖)) :
    seriesMass (A*B)=seriesMass A*seriesMass B := by
  simpa only [seriesMass,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using
    (hasSum_sum_range_mul_of_summable_norm hA hB).tsum_eq

theorem bounded_product {ι : Type*} (s : Finset ι) (β : ℝ) (hβ : β < -1)
    (F : ι→PowerSeries ℝ)
    (hF : ∀i∈s,∃C : ℝ,0 < C ∧ ∀j,0 ≤ PowerSeries.coeff j (F i) ∧
      PowerSeries.coeff j (F i) ≤ C*powerTail β j) :
    ∃C : ℝ,0 < C ∧ ∀j,0 ≤ PowerSeries.coeff j (∏i∈s,F i) ∧
      PowerSeries.coeff j (∏i∈s,F i) ≤ C*powerTail β j := by
  obtain ⟨C,hC,hb⟩ := finite_product_decay s β hβ (fun _ : Unit => F) (by
    intro i hi
    obtain ⟨D,hD,hd⟩ := hF i hi
    exact ⟨D,hD,fun _ j => hd j⟩)
  exact ⟨C,hC,hb ()⟩

theorem seriesMass_prod {ι : Type*} (s : Finset ι) (β : ℝ) (hβ : β < -1)
    (F : ι→PowerSeries ℝ)
    (hF : ∀i∈s,∃C : ℝ,0 < C ∧ ∀j,0 ≤ PowerSeries.coeff j (F i) ∧
      PowerSeries.coeff j (F i) ≤ C*powerTail β j) :
    seriesMass (∏i∈s,F i)=∏i∈s,seriesMass (F i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,seriesMass,PowerSeries.coeff_one]; simp
  | @insert i s hi ih =>
    have hs := fun r hr => hF r (mem_insert_of_mem hr)
    obtain ⟨Ci,hCi,hbi⟩ := hF i (mem_insert_self i s)
    obtain ⟨Cs,hCs,hbs⟩ := bounded_product s β hβ F hs
    have hsi := (coefficients_summable β hβ (F i) Ci hbi).abs
    have hss := (coefficients_summable β hβ (∏r∈s,F r) Cs hbs).abs
    simp only [← Real.norm_eq_abs] at hsi hss
    rw [prod_insert hi,seriesMass_mul _ _ hsi hss,ih hs,prod_insert hi]

theorem endpoint_sum_insert {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i∉s)
    (A M : ι→ℝ) :
    (∑r∈insert i s,A r*∏t∈(insert i s).erase r,M t)=
      A i*(∏t∈s,M t)+(∑r∈s,A r*∏t∈s.erase r,M t)*M i := by
  rw [sum_insert hi,erase_insert hi]
  congr 1
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr
  have hir : i≠r := by intro h;subst r;exact hi hr
  have hnot : i∉s.erase r := fun h => hi (mem_of_mem_erase h)
  rw [erase_insert_of_ne hir,prod_insert hnot]
  ring

/-- Fixed finite products retain every critical cap mass. The empty product
has zero tail, and zero tail constants are permitted for faster factors. -/
theorem finite_product_tail_limit {ι : Type*} [DecidableEq ι] (s : Finset ι) (β : ℝ) (hβ : β < -1)
    (F : ι→PowerSeries ℝ) (A : ι→ℝ)
    (hF : ∀i∈s,∃C : ℝ,0 < C ∧ ∀j,0 ≤ PowerSeries.coeff j (F i) ∧
      PowerSeries.coeff j (F i) ≤ C*powerTail β j)
    (ht : ∀i∈s,Tendsto (fun j => PowerSeries.coeff j (F i)/powerTail β j) atTop (𝓝 (A i))) :
    Tendsto (fun j => PowerSeries.coeff j (∏i∈s,F i)/powerTail β j) atTop
      (𝓝 (∑i∈s,A i*∏r∈s.erase i,seriesMass (F r))) := by
  revert hF ht
  induction s using Finset.induction_on with
  | empty =>
    intro _ _
    simp only [prod_empty,sum_empty]
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with j hj
    rw [PowerSeries.coeff_one,ite_eq_right (by omega),zero_div]
  | @insert i s hi ih =>
    intro hF ht
    have hFs := fun r hr => hF r (mem_insert_of_mem hr)
    have hts := fun r hr => ht r (mem_insert_of_mem hr)
    obtain ⟨Ci,hCi,hbi⟩ := hF i (mem_insert_self i s)
    obtain ⟨Cs,hCs,hbs⟩ := bounded_product s β hβ F hFs
    have hc := convolution_tail_limit β hβ (fun j => PowerSeries.coeff j (F i))
      (fun j => PowerSeries.coeff j (∏r∈s,F r)) Ci Cs (A i)
      (∑r∈s,A r*∏t∈s.erase r,seriesMass (F t)) hCi hCs hbi hbs
      (ht i (mem_insert_self i s)) (ih hFs hts)
    change Tendsto _ _ (𝓝 (A i*seriesMass (∏r∈s,F r)+
      (∑r∈s,A r*∏t∈s.erase r,seriesMass (F t))*seriesMass (F i))) at hc
    rw [seriesMass_prod s β hβ F hFs,←endpoint_sum_insert s i hi] at hc
    apply hc.congr
    intro j
    rw [prod_insert hi,PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
end WP.V5.Stage1.SphereCap
