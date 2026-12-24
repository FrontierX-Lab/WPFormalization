import Mathlib.MeasureTheory.Integral.Pi

/-! Two genuinely integrable signed coordinates in an unnormalized finite
product. No probability normalization or default-integral argument. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Stage1.PairSigned

/-- Two separate actual coordinates are integrable, and every other finite
measure mass occurs once in their integral. Zero masses are allowed. -/
theorem integrable_integral_pi_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι→Type*} [∀i,MeasurableSpace (E i)] (mu : (i : ι)→Measure (E i))
    [∀i,IsFiniteMeasure (mu i)] (c d : ι) (hcd : c≠d)
    (F : E c→ℝ) (Q : E d→ℝ) (hF : Integrable F (mu c)) (hQ : Integrable Q (mu d)) :
    Integrable (fun x : (i : ι)→E i=>F (x c)*Q (x d)) (Measure.pi mu) ∧
    (∫x : (i : ι)→E i,F (x c)*Q (x d) ∂Measure.pi mu)=
      (∏i∈(Finset.univ.erase c).erase d,(mu i univ).toReal)*
        (∫y,F y ∂mu c)*(∫y,Q y ∂mu d):=by
  let H : (i : ι)→E i→ℝ:=Function.update (Function.update (fun _ _=>1) c F) d Q
  have hH (i : ι) : Integrable (H i) (mu i):=by
    by_cases hd : i=d
    · subst i
      simpa [H] using hQ
    · by_cases hc : i=c
      · subst i
        simpa [H,hd] using hF
      · simp [H,hd,hc]
  have product_two (x : (i : ι)→E i) : (∏i,H i (x i))=F (x c)*Q (x d):=by
    have hc : c∈(Finset.univ : Finset ι):=Finset.mem_univ c
    have hd : d∈(Finset.univ.erase c : Finset ι):=Finset.mem_erase.mpr ⟨hcd.symm,Finset.mem_univ d⟩
    rw [←Finset.mul_prod_erase _ _ hc,←Finset.mul_prod_erase _ _ hd]
    have hrest : (∏i∈(Finset.univ.erase c).erase d,H i (x i))=1:=by
      apply Finset.prod_eq_one
      intro i hi
      have hid : i≠d:=(Finset.mem_erase.mp hi).1
      have hic : i≠c:=(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [H,hid,hic]
    simp [H,hcd,hrest]
  refine ⟨?_,?_⟩
  · simpa only [product_two] using Integrable.fintype_prod_dep hH
  · rw [←show (fun x : (i : ι)→E i=>∏i,H i (x i))=(fun x=>F (x c)*Q (x d)) from funext product_two,
      integral_fintype_prod_eq_prod]
    have hc : c∈(Finset.univ : Finset ι):=Finset.mem_univ c
    have hd : d∈(Finset.univ.erase c : Finset ι):=Finset.mem_erase.mpr ⟨hcd.symm,Finset.mem_univ d⟩
    rw [←Finset.mul_prod_erase _ _ hc,←Finset.mul_prod_erase _ _ hd]
    have hrest : (∏i∈(Finset.univ.erase c).erase d,∫y,H i y ∂mu i)=
        ∏i∈(Finset.univ.erase c).erase d,(mu i univ).toReal:=by
      apply Finset.prod_congr rfl
      intro i hi
      have hid : i≠d:=(Finset.mem_erase.mp hi).1
      have hic : i≠c:=(Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [H,hid,hic,measureReal_def]
    simp only [hrest]
    have hHc : H c=F:=by simp [H,hcd]
    have hHd : H d=Q:=by simp [H]
    rw [hHc,hHd]
    ring

end WP.V5.Stage1.PairSigned
