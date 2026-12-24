import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalUniformTwoSampleTimes
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm

/-! The exact order statistics of an arbitrary number of original independent
uniform times on the physical unit interval. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.MeasuredReroot

private abbrev V (n : ℕ) := Fin n → ℝ

private theorem measurePreserving_reorderRealCoordinates (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun h : V n => fun i => h (σ i)) := by
  convert volume_measurePreserving_piCongrLeft (fun _ : Fin n => ℝ) σ.symm using 1
  funext h i
  have he := MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => ℝ) h (σ i)
  rw [Equiv.symm_apply_apply] at he
  exact he.symm

/-- Distinct slots have almost surely distinct real Lebesgue coordinates. -/
theorem ae_injective_finRealCoordinates (n : ℕ) :
    ∀ᵐ p ∂(volume : Measure (V n)), Function.Injective p := by
  cases n with
  | zero => exact ae_of_all _ fun _ i => Fin.elim0 i
  | succ n =>
    have hPair (i j : Fin (n + 1)) (hij : i ≠ j) :
        ∀ᵐ p ∂(volume : Measure (V (n + 1))), p i ≠ p j := by
      let e : V (n + 1) ≃ᵐ ℝ × V n :=
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hE : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
      have hM : MeasurableSet {q : ℝ × V n | q.1 ≠ q.2 k} := by
        change MeasurableSet {q : ℝ × V n | q.1 = q.2 k}ᶜ
        exact (measurableSet_eq_fun measurable_fst
          ((measurable_pi_apply (X := fun _ : Fin n => ℝ) k).comp measurable_snd)).compl
      have hA : ∀ᵐ q ∂(volume : Measure (ℝ × V n)), q.1 ≠ q.2 k := by
        change ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure (V n))), q.1 ≠ q.2 k
        refine (Measure.ae_prod_iff_ae_ae hM).2 (ae_of_all _ fun a => ?_)
        have h : ∀ᵐ r ∂(volume : Measure (V n)), r k ≠ a :=
          Measure.ae_eval_ne (fun _ => (volume : Measure ℝ)) k a
        exact h.mono fun _ hne => Ne.symm hne
      rw [← hE.map_eq] at hA
      have hBack := (ae_map_iff hE.measurable.aemeasurable hM).1 hA
      filter_upwards [hBack] with p hp
      change p i ≠ p (i.succAbove k) at hp
      simpa only [hk] using hp
    have hAll (i : Fin (n + 1)) :
        ∀ᵐ p ∂(volume : Measure (V (n + 1))), ∀ j, i ≠ j → p i ≠ p j := by
      rw [ae_all_iff]
      intro j
      by_cases h : i = j
      · exact ae_of_all _ fun _ hn => (hn h).elim
      · exact (hPair i j h).mono fun _ hne _ => hne
    have hBoth : ∀ᵐ p ∂(volume : Measure (V (n + 1))),
        ∀ i j, i ≠ j → p i ≠ p j := by
      rw [ae_all_iff]
      exact hAll
    exact hBoth.mono fun _ h _ _ he => not_ne_iff.mp fun hn => h _ _ hn he

/-- The original sorted sample, built from its actual sample values. -/
def sortedOriginalUniformTimes (n : ℕ) (p : V n) : V n := p ∘ Tuple.sort p

/-- Strict increasing order of all times inside the physical unit interval. -/
def originalOrderedUniformTimes (n : ℕ) : Set (V n) :=
  {p | (∀ i, p i ∈ Ioo (0 : ℝ) 1) ∧ StrictMono p}

theorem measurableSet_originalOrderedUniformTimes (n : ℕ) :
    MeasurableSet (originalOrderedUniformTimes n) := by
  have h : originalOrderedUniformTimes n =
      (⋂ i : Fin n, (fun p : V n => p i) ⁻¹' Ioo (0 : ℝ) 1) ∩
        ⋂ (i : Fin n) (j : Fin n) (_ : i < j), {p : V n | p i < p j} := by
    ext p
    simp only [originalOrderedUniformTimes, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    rfl
  rw [h]
  exact (MeasurableSet.iInter fun i => measurable_pi_apply i measurableSet_Ioo).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j))

private theorem strictMono_sortedOriginalUniformTimes (n : ℕ) {p : V n}
    (hp : Function.Injective p) : StrictMono (sortedOriginalUniformTimes n p) :=
  (Tuple.monotone_sort p).strictMono_of_injective (hp.comp (Tuple.sort p).injective)

/-- Sorting the original independent uniform times multiplies constant Lebesgue density
by the number of permutations on the strictly ordered physical grid. -/
theorem original_sortedUniformTimes_lintegral (n : ℕ) (F : V n → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ p, F (sortedOriginalUniformTimes n p)
      ∂Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1))) =
    (n.factorial : ℝ≥0∞) * (∫⁻ p in originalOrderedUniformTimes n, F p) := by
  classical
  let C : Set (V n) := univ.pi fun _ => Ioo 0 1
  let O := originalOrderedUniformTimes n
  let f (σ : Equiv.Perm (Fin n)) (p : V n) := fun i => p (σ i)
  let E (σ : Equiv.Perm (Fin n)) := f σ ⁻¹' O
  have hmp (σ : Equiv.Perm (Fin n)) : MeasurePreserving (f σ) :=
    measurePreserving_reorderRealCoordinates n σ
  have hO : MeasurableSet O := measurableSet_originalOrderedUniformTimes n
  have hE (σ : Equiv.Perm (Fin n)) : MeasurableSet (E σ) := (hmp σ).measurable hO
  have hsort (p : V n) (σ : Equiv.Perm (Fin n)) (hp : p ∈ E σ) :
      sortedOriginalUniformTimes n p = f σ p :=
    ((Tuple.comp_sort_eq_comp_iff_monotone (f := p) (σ := σ)).2 hp.2.monotone).symm
  have hdisj : Pairwise (fun σ τ => Disjoint (E σ) (E τ)) := by
    intro σ τ hne
    refine Set.disjoint_left.2 fun p hp hq => hne ?_
    have hi : Function.Injective p := by
      intro i j he
      have h' : f σ p (σ.symm i) = f σ p (σ.symm j) := by
        simpa only [f, Equiv.apply_symm_apply] using he
      exact σ.symm.injective (hp.2.injective h')
    apply Equiv.ext
    intro i
    apply hi
    exact congrFun ((hsort p σ hp).symm.trans (hsort p τ hq)) i
  have hAE : C =ᵐ[(volume : Measure (V n))] ⋃ σ, E σ := by
    filter_upwards [ae_injective_finRealCoordinates n] with p hDistinct
    apply propext
    constructor
    · intro hp
      refine mem_iUnion.mpr ⟨Tuple.sort p, ?_⟩
      exact ⟨fun i => hp (Tuple.sort p i) (mem_univ _),
        strictMono_sortedOriginalUniformTimes n hDistinct⟩
    · intro hp i _
      obtain ⟨σ, hσ⟩ := mem_iUnion.mp hp
      have hi := hσ.1 (σ.symm i)
      simpa only [f, Equiv.apply_symm_apply] using hi
  have hProd : Measure.pi (fun _ : Fin n => (volume : Measure ℝ).restrict (Ioo 0 1)) =
      (volume : Measure (V n)).restrict C := (Measure.restrict_pi_pi _ _).symm
  rw [hProd, Measure.restrict_congr_set hAE, lintegral_iUnion hE hdisj, tsum_fintype]
  have hTerm (σ : Equiv.Perm (Fin n)) :
      (∫⁻ p in E σ, F (sortedOriginalUniformTimes n p)) = ∫⁻ p in O, F p := by
    calc
      _ = ∫⁻ p in E σ, F (f σ p) := by
        refine setLIntegral_congr_fun (hE σ) fun p hp => ?_
        rw [hsort p σ hp]
      _ = _ := (hmp σ).setLIntegral_comp_preimage hO hF
  simp_rw [hTerm]
  simp [Fintype.card_perm, nsmul_eq_mul, O]

end WP.V5.Brownian.MeasuredReroot
