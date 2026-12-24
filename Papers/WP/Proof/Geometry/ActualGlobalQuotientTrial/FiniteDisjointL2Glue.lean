import Papers.WP.Proof.Geometry.ActualGlobalQuotientTrial.DisjointLocalFunctionGlue

/-! Finite genuine disjoint patches glue L2 functions, with the original
fallback unchanged off their union. This is a finite measure-theoretic proof,
not an assumed H1 extension or a surface energy comparison. -/

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace WP.V5.Stage1.FermiCollar

theorem finite_disjoint_L2_function_glue {I X : Type*} [Finite I] [MeasurableSpace X]
    (mu : Measure X) (S : I → Set X) (hS : ∀ i, MeasurableSet (S i))
    (hdisj : Pairwise (fun i j => Disjoint (S i) (S j)))
    (u : I → X → ℂ) (hu : ∀ i, MemLp (u i) 2 (mu.restrict (S i)))
    (fallback : X → ℂ) (hf : MemLp fallback 2 mu) :
    ∃ v : X → ℂ, MemLp v 2 mu ∧ (∀ i x, x ∈ S i → v x = u i x) ∧
      (∀ x, (∀ i, x ∉ S i) → v x = fallback x) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨v, hv, hout⟩ := disjoint_local_function_glue S hdisj u fallback
  have hsum : MemLp (∑ i, (S i).indicator (u i)) 2 mu :=
    memLp_finsetSum' Finset.univ (fun i _ => (memLp_indicator_iff_restrict (hS i)).mpr (hu i))
  have hrest := hf.indicator (MeasurableSet.iUnion hS).compl
  have hi := hsum.add hrest
  have heq : (∑ i, (S i).indicator (u i)) + (⋃ i, S i)ᶜ.indicator fallback = v := by
    funext x
    simp only [Pi.add_apply, Finset.sum_apply]
    by_cases hx : ∃ i, x ∈ S i
    · obtain ⟨i, hxi⟩ := hx
      have hun : x ∈ ⋃ j, S j := mem_iUnion.mpr ⟨i, hxi⟩
      rw [indicator_of_notMem (by simpa only [mem_compl_iff] using not_not.mpr hun) fallback,
        add_zero, hv i x hxi]
      rw [Finset.sum_eq_single i]
      · exact indicator_of_mem hxi (u i)
      · intro j _hj hji
        apply indicator_of_notMem
        exact fun hxj => disjoint_left.mp (hdisj hji) hxj hxi
      · intro hi
        exact (hi (Finset.mem_univ i)).elim
    · have hnone : ∀ i, x ∉ S i := fun i hxi => hx ⟨i, hxi⟩
      have hcompl : x ∈ (⋃ i, S i)ᶜ := by
        intro hin
        obtain ⟨i, hi⟩ := mem_iUnion.mp hin
        exact hnone i hi
      rw [indicator_of_mem hcompl fallback, hout x hnone]
      have hs : ∑ i, (S i).indicator (u i) x = 0 := by
        apply Finset.sum_eq_zero
        intro i _hi
        exact indicator_of_notMem (hnone i) (u i)
      rw [hs, zero_add]
  rw [heq] at hi
  exact ⟨v, hi, hv, hout⟩

end WP.V5.Stage1.FermiCollar
