import Papers.WP.Proof.Geometry.ActualWeakOpenGluing.WeakGradientOpenGluing

/-! Genuine weak IBP equations are local on arbitrary open covers. A compact
smooth test uses a finite subcover and the already proved TWO-open formula;
there is no additional classical local-to-global hypothesis. -/

noncomputable section

open Set MeasureTheory

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets

theorem weakGradientOn_iUnion_open {I : Type*} (V : I → Set Plane) (hV : ∀ i, IsOpen (V i))
    (f gx gy : Plane → ℂ) (hw : ∀ i, WeakGradientOn (V i) f gx gy) :
    WeakGradientOn (⋃ i, V i) f gx gy := by
  classical
  have hloc (g : Plane → ℂ) (hg : ∀ i, LocallyIntegrableOn g (V i) volume) :
      LocallyIntegrableOn g (⋃ i, V i) volume := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    have h := hg i x hi
    rw [(hV i).nhdsWithin_eq hi] at h
    exact h.filter_mono nhdsWithin_le_nhds
  have hEmpty : WeakGradientOn ∅ f gx gy := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      exact False.elim hx
    · intro x hx
      exact False.elim hx
    · intro x hx
      exact False.elim hx
    · intro phi _hd _hc _hs
      simp only [Measure.restrict_empty, integral_zero_measure, neg_zero, and_self]
  have hfinite (s : Finset I) : WeakGradientOn (⋃ i ∈ s, V i) f gx gy := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty] using hEmpty
    | @insert i s _his ih =>
      convert weakGradientOn_union_open (hV i)
        (isOpen_biUnion fun j (_hj : j ∈ s) => hV j) (hw i) ih using 1
      ext x
      simp
  refine ⟨hloc f (fun i => (hw i).1), hloc gx (fun i => (hw i).2.1),
    hloc gy (fun i => (hw i).2.2.1), ?_⟩
  intro phi hphi hc hs
  obtain ⟨s, hsub⟩ := hc.isCompact.elim_finite_subcover V hV hs
  have ht := weakGradientOn_full_formula (hfinite s) phi hphi hc hsub
  have hd (w : Plane) : tsupport (fun p => fderiv ℝ phi p w) ⊆ ⋃ i, V i :=
    (tsupport_fderiv_apply_subset ℝ w).trans hs
  rw [actual_test_mul_integral_full _ (testX phi) (hd (1, 0)) f,
    actual_test_mul_integral_full _ (testY phi) (hd (0, 1)) f,
    actual_test_mul_integral_full _ phi hs gx, actual_test_mul_integral_full _ phi hs gy]
  exact ht

end WP.V5.Stage1.FermiCollar
