import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane Classical ENNReal
namespace WP.V5.Stage1.CyclicUnfold
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.RootClosed
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.PositiveTupleSplit
open WP.External.HyperbolicPacking

variable (B : BorderedGeometry.{u,v}) (h : DeckRegularity B.surface)

/-- Exact outer sum over ACTUAL complete source peripheral labels. The
complete conjugacy/primitive geometry in P is explicit; a bare number n does
not substitute for a cusp catalogue. -/
theorem parabolic_tuple_label_partition {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)
    (R : ℝ) (j : ℕ) (f : (Fin j → PSL2) → ℝ≥0∞) (x : PSL2) :
    tupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j) f x =
      ∑' i : Fin n, tupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j) f x := by
  symm
  unfold tupleSum
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro a
  by_cases ha : a∈parabolicTupleSubset B h j
  · obtain ⟨i,hi⟩ := (parabolicTuple_mem_iff_peripheral_orbit B h P j a).mp ha
    rw [tsum_eq_single i]
    · simp only [ha,hi,ite_true]
    · intro m hne
      have hm : a∉cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator m) j := by
        intro hm
        exact hne (peripheral_orbit_tuple_unique B h P j a m i hm hi)
      simp only [hm,ite_false]
  · have hn (i : Fin n) : a∉cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j := by
      intro hi
      exact ha ((parabolicTuple_mem_iff_peripheral_orbit B h P j a).mpr ⟨i,hi⟩)
    simp only [ha,hn,ite_false,tsum_zero]

theorem parabolic_quotient_label_partition {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)
    (R : ℝ) (j : ℕ) (hj : 0<j) (f : (Fin j → PSL2) → ℝ≥0∞)
    (fr : FrameBundle (sourceGroup B.surface h)) :
    quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr =
      ∑' i : Fin n, quotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr := by
  induction fr using Quotient.inductionOn with
  | h x => exact parabolic_tuple_label_partition B h P R j f x

/-- The complete parabolic term is the sum of the intrinsic actual cusp
cyclic-cover fibres, with BOTH primitive signs inside each summand. This does
not yet identify those fibres with one normalized universal Upar model. -/
theorem parabolic_cyclic_cover_expansion {n : ℕ} (P : PeripheralSystem (sourceGroup B.surface h) n)
    (R : ℝ) (j : ℕ) (hj : 0<j) (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j (parabolicTupleSubset B h j)
      (parabolicTupleSubset_invariant B h j) f fr ∂frameMeasure (sourceGroup B.surface h))=
      ∑' i : Fin n, ∫⁻ fr, quotientTupleSum
        (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))) R j univ
        (univ_tuple_invariant _ j) f fr ∂frameMeasure
          (subgroupSurface (sourceGroup B.surface h) (Subgroup.zpowers (P.generator i))) := by
  calc
    _ = ∫⁻ fr, ∑' i : Fin n, quotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr ∂frameMeasure (sourceGroup B.surface h) :=
      lintegral_congr (parabolic_quotient_label_partition B h P R j hj f)
    _ = ∑' i : Fin n, ∫⁻ fr, quotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f fr ∂frameMeasure (sourceGroup B.surface h) :=
      lintegral_tsum (fun i => (measurable_quotientTupleSum (sourceGroup B.surface h) R j
        (cyclicOrbitTupleSubset (sourceGroup B.surface h) (P.generator i) j)
        (cyclicOrbitTupleSubset_invariant _ _ j hj) f hf).aemeasurable)
    _ = _ := by
      apply tsum_congr
      intro i
      exact cyclic_orbit_frame_integral (sourceGroup B.surface h) (P.generator i)
        (peripheral_native_primitive _ P i) R j hj f hf

end WP.V5.Stage1.CyclicUnfold
