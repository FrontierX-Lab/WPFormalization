import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped BigOperators ENNReal
namespace WP.V5.Stage1.PairWPProduct
universe u

private theorem prod_erase_succAbove {n : ℕ} {M : Type*} [CommMonoid M]
    (c : Fin (n+1)) (d : Fin n) (f : Fin (n+1)→M) :
    (∏i∈Finset.univ.erase d,f (c.succAbove i))=
      ∏i∈(Finset.univ.erase c).erase (c.succAbove d),f i:=by
  classical
  apply Finset.prod_bij (fun i _hi=>c.succAbove i)
  · intro i hi
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hi ⊢
    exact ⟨fun he=>hi (c.succAbove_right_injective he),c.succAbove_ne i⟩
  · intro i _hi j _hj he
    exact c.succAbove_right_injective he
  · intro j hj
    simp only [Finset.mem_erase,Finset.mem_univ,and_true] at hj
    obtain ⟨i,hi⟩:=Fin.exists_succAbove_eq hj.2
    refine ⟨i,?_,hi⟩
    simp only [Finset.mem_erase,Finset.mem_univ,and_true]
    intro he
    exact hj.1 (he ▸ hi).symm
  · intro i _hi
    rfl

/-- Two distinct coordinates of the literal finite product measure factor
with ALL other unnormalized masses. No probability or positive-mass input. -/
theorem lintegral_pi_two_succAbove {n : ℕ} {alpha : Fin (n+1)→Type u}
    [∀i,MeasurableSpace (alpha i)] (mu : ∀i,Measure (alpha i)) [∀i,SigmaFinite (mu i)]
    (c : Fin (n+1)) (d : Fin n)
    (F : alpha c→ℝ≥0∞) (G : alpha (c.succAbove d)→ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻x,F (x c)*G (x (c.succAbove d)) ∂Measure.pi mu)=
      (∏i∈(Finset.univ.erase c).erase (c.succAbove d),mu i univ)*
        (∫⁻x,F x ∂mu c)*(∫⁻x,G x ∂mu (c.succAbove d)):=by
  let e:=MeasurableEquiv.piFinSuccAbove alpha c
  let H : alpha c×(∀i : Fin n,alpha (c.succAbove i))→ℝ≥0∞:=fun z=>F z.1*G (z.2 d)
  have hm : Measurable H:=(hF.comp measurable_fst).mul (hG.comp ((measurable_pi_apply d).comp measurable_snd))
  have hEv : Measurable (fun b : (∀i : Fin n,alpha (c.succAbove i))=>G (b d)):=
    hG.comp (measurable_pi_apply d)
  have he:=(measurePreserving_piFinSuccAbove mu c).lintegral_comp hm
  change (∫⁻x,H (e x) ∂Measure.pi mu)=_ at he
  calc
    _=∫⁻z,H z ∂(mu c).prod (Measure.pi (fun i : Fin n=>mu (c.succAbove i))):=he
    _=(∫⁻a,F a ∂mu c)*(∫⁻b,G (b d) ∂Measure.pi (fun i : Fin n=>mu (c.succAbove i))):=by
      rw [lintegral_prod _ hm.aemeasurable]
      dsimp only [H]
      simp_rw [lintegral_const_mul _ hEv]
      exact lintegral_mul_const _ hF
    _=_:=by
      have hg:=lintegral_map hG (measurable_pi_apply d)
        (μ:=Measure.pi (fun i : Fin n=>mu (c.succAbove i)))
      rw [←hg,Measure.pi_map_eval,lintegral_smul_measure,smul_eq_mul]
      rw [prod_erase_succAbove c d (fun i=>mu i univ)]
      ac_rfl


/-- The same exact two-coordinate factorization at arbitrary finite order,
including the empty-order case by elimination of its nonexistent index. -/
theorem lintegral_fin_pi_two {q : ℕ} {alpha : Fin q→Type u}
    [∀i,MeasurableSpace (alpha i)] (mu : ∀i,Measure (alpha i)) [∀i,SigmaFinite (mu i)]
    (c d : Fin q) (hcd : c≠d) (F : alpha c→ℝ≥0∞) (G : alpha d→ℝ≥0∞)
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻x,F (x c)*G (x d) ∂Measure.pi mu)=
      (∏i∈(Finset.univ.erase c).erase d,mu i univ)*
        (∫⁻x,F x ∂mu c)*(∫⁻x,G x ∂mu d):=by
  cases q with
  | zero =>exact Fin.elim0 c
  | succ q =>
    obtain ⟨d,rfl⟩:=Fin.exists_succAbove_eq hcd.symm
    exact lintegral_pi_two_succAbove mu c d F G hF hG

end WP.V5.Stage1.PairWPProduct

