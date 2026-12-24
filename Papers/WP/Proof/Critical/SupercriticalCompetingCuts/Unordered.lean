import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Permutation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts

lemma range_comp_perm {A : Type*} {r : ℕ} (f : Fin r → A) (e : Equiv.Perm (Fin r)) :
    Finset.univ.image (fun i => f (e i))=Finset.univ.image f := by
  classical
  ext a
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  · rintro ⟨i,hi⟩
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ⟨j,hi⟩

/-- A finite physical set, with existential ordering; not an orbit coefficient. -/
def UnorderedWitness {A : Type*} {r : ℕ} (p : (Fin r → A) → Prop) :=
  {s : Finset A // ∃ f : Fin r → A, p f ∧ Finset.univ.image f=s}

/-- Every actual unordered set has exactly r! distinct re-orderings in any
permutation-closed injective tuple family. -/
theorem unordered_count_eq_factorial_inverse {A : Type*} {r : ℕ}
    (p : (Fin r → A) → Prop) (hi : ∀ f, p f → Function.Injective f)
    (hp : ∀ f, p f → ∀ e : Equiv.Perm (Fin r), p (fun i => f (e i))) :
    (∑' _s : UnorderedWitness p, (1:ℝ≥0∞)) =
      (r.factorial:ℝ≥0∞)⁻¹ * ∑' _f : {f : Fin r → A // p f}, (1:ℝ≥0∞) := by
  let pick (s : UnorderedWitness p) : Fin r → A := Classical.choose s.property
  have hPick (s : UnorderedWitness p) : p (pick s) ∧ Finset.univ.image (pick s)=s.val :=
    Classical.choose_spec s.property
  let F : UnorderedWitness p × Equiv.Perm (Fin r) → {f : Fin r → A // p f} :=
    fun a => ⟨fun i => pick a.1 (a.2 i),hp (pick a.1) (hPick a.1).1 a.2⟩
  have hF : Function.Injective F := by
    rintro ⟨s,e⟩ ⟨t,d⟩ he
    have hfun := congrArg Subtype.val he
    have hs : s=t := by
      apply Subtype.ext
      have hr := congrArg (fun f : Fin r → A => Finset.univ.image f) hfun
      change Finset.univ.image (fun i => pick s (e i))=
        Finset.univ.image (fun i => pick t (d i)) at hr
      rw [range_comp_perm,range_comp_perm,(hPick s).2,(hPick t).2] at hr
      exact hr
    subst t
    have hed : e=d := by
      apply Equiv.ext
      intro i
      exact hi (pick s) (hPick s).1 (congrFun hfun i)
    subst d
    rfl
  have hSurj : Function.Surjective F := by
    intro f
    let s : UnorderedWitness p := ⟨Finset.univ.image f.val,f.val,f.property,rfl⟩
    have hFind (i : Fin r) : ∃ j, pick s j = f.val i := by
      have hMem : f.val i ∈ Finset.univ.image (pick s) := by
        rw [(hPick s).2]
        exact Finset.mem_image_of_mem f.val (Finset.mem_univ i)
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hMem
      exact ⟨j,hj⟩
    choose f' hf' using hFind
    have hInjective : Function.Injective f' := by
      intro i j hij
      exact hi f.val f.property ((hf' i).symm.trans ((congrArg (pick s) hij).trans (hf' j)))
    let e : Equiv.Perm (Fin r) := Equiv.ofBijective f' ⟨hInjective,Finite.surjective_of_injective hInjective⟩
    exact ⟨⟨s,e⟩,Subtype.ext (funext hf')⟩
  have hsum := (Equiv.ofBijective F ⟨hF,hSurj⟩).tsum_eq
    (fun _ : {f : Fin r → A // p f} => (1:ℝ≥0∞))
  have heq : (∑' _a : UnorderedWitness p × Equiv.Perm (Fin r), (1:ℝ≥0∞))=
      (r.factorial:ℝ≥0∞)*(∑' _s : UnorderedWitness p, (1:ℝ≥0∞)) := by
    rw [ENNReal.tsum_prod']
    simp only [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_perm,
      Fintype.card_fin,nsmul_eq_mul,mul_one]
    rw [←ENNReal.tsum_mul_left]
    simp only [mul_one]
  rw [heq] at hsum
  have hfac : (r.factorial:ℝ≥0∞) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  calc
    _ = (r.factorial:ℝ≥0∞)⁻¹ *
        ((r.factorial:ℝ≥0∞)*(∑' _s : UnorderedWitness p, (1:ℝ≥0∞))) := by
      rw [←mul_assoc,ENNReal.inv_mul_cancel hfac (by simp),one_mul]
    _ = _ := congrArg (fun x => (r.factorial:ℝ≥0∞)⁻¹*x) hsum

theorem unordered_count_le_factorial_inverse {A : Type*} {r : ℕ}
    (p : (Fin r → A) → Prop) (hi : ∀ f, p f → Function.Injective f)
    (hp : ∀ f, p f → ∀ e : Equiv.Perm (Fin r), p (fun i => f (e i))) :
    (∑' _s : UnorderedWitness p, (1:ℝ≥0∞)) ≤
      (r.factorial:ℝ≥0∞)⁻¹ * ∑' _f : {f : Fin r → A // p f}, (1:ℝ≥0∞) :=
  (unordered_count_eq_factorial_inverse p hi hp).le

end WP.V5.CompetingCuts
