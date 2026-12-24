import Papers.WP.Proof.Local.TwoRootKernelFold.OrderedCoefficient
import Papers.WP.Proof.Local.TwoCarrierTypedOuter.Fubini
import Papers.WP.Proof.Local.TwoCarrierHistogram.Multinomial

/-! Same-source identification of the printed exterior histogram density. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
open Set MeasureTheory
open scoped Classical ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelFold
open WP.External WP.Critical WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.RawFibre
open WP.V5.GenuineChildCut WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairRootBudget WP.V5.Stage1.PairHistogram
open WP.V5.Stage1.PairTypedSigned WP.V5.Stage1.PairTypedOuter WP.V5.Stage1.PairUncappedHist
open WP.V5.Stage1.PairTypedEdges WP.V5.Stage1.FullJointMatching

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P} (F : FibreFamily G)

/-- The complete labels and cusp histogram identity preserves each original
genus selection, with the physical Jacobian and the two slot factors. -/
theorem printed_ordered_exterior_filtered_eq_uncapped {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (keep : (Fin (Fintype.card (Vertex p)+1) → ℕ) → Prop) [DecidablePred keep] :
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    (∑' t : ExteriorInner n p,
      if keep t.1 then printedNNTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x else 0) =
      ((∏ e, ENNReal.ofReal (x.val e)) *
        (((k1.factorial : ℝ≥0∞) * (k2.factorial : ℝ≥0∞))⁻¹)) *
        (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        ∑' a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)),
          if keep a.1 then
            if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
              uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q
            else 0
          else 0 := by
  let Q := Fin (Fintype.card (Vertex p)+1)
  let U : Finset Q := {selectedRoots p 0, selectedRoots p 1}
  let K (h' : Q → ℕ) (a : Q →₀ ℕ) :=
    if keep h' then
      if ExteriorTypes p h' a (h ∘ selectedRoots p) (d ∘ selectedRoots p) then
        uncappedHistogramKernel F g p (Equiv.refl _) h' a x R S hR hS j k hj hk f q
      else 0
    else 0
  let A := ((∏ e, ENNReal.ofReal (x.val e)) *
      (((k1.factorial : ℝ≥0∞) * (k2.factorial : ℝ≥0∞))⁻¹)) *
        (ENNReal.ofReal (cuspVolume G g n))⁻¹
  let D (a : (Q → ℕ) × (Fin n → Q)) :=
    if keep a.1 then
      if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
        uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q
      else 0
    else 0
  have hSel (h' : Q → ℕ) (a : Q →₀ ℕ) :
      ExteriorTypes p h' a (h ∘ selectedRoots p) (d ∘ selectedRoots p) ↔
        (∀ i∈U,h' i=h i) ∧ (∀ i∈U,a i=d i) := by
    constructor
    · intro hc
      refine ⟨?_,?_⟩
      · intro v hv
        simp only [U,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (hc 0).1
        · exact (hc 1).1
      · intro v hv
        simp only [U,Finset.mem_insert,Finset.mem_singleton] at hv
        rcases hv with rfl | rfl
        · exact (hc 0).2
        · exact (hc 1).2
    · intro hc i
      have hv : selectedRoots p i ∈ U := by fin_cases i <;> simp [U]
      exact ⟨hc.1 _ hv,hc.2 _ hv⟩
  have he (h' : Q → ℕ) (cs : Fin n → Q) : D (h',cs) = K h' (cutCuspHistogram cs) := by
    simp only [D,K,hSel]
    exact congrArg (fun z : ℝ≥0∞ => if keep h' then
        if (∀ i∈U,h' i=h i) ∧ (∀ i∈U,cutCuspHistogram cs i=d i) then z else 0
      else 0)
      (exterior_labels_eq_histogram F g p (Equiv.refl _) h' cs x R S hR hS j k hj hk f q)
  change (∑' t : ExteriorInner n p,
    if keep t.1 then printedNNTerm F g n k1 k2 (h ∘ selectedRoots p)
      (d ∘ selectedRoots p) R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x else 0) = A * ∑' a,D a
  rw [ENNReal.tsum_sigma', ENNReal.tsum_prod', ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro h'
  simp_rw [he]
  rw [tsum_fintype (f := fun cs => K h' (cutCuspHistogram cs)),
    complete_cusp_histogram_NN n _ (K h'),Finset.mul_sum,
    ←Finset.tsum_subtype (Finset.finsuppAntidiag Finset.univ n)]
  apply tsum_congr
  intro a
  dsimp only [printedNNTerm,coefficient,edgeCount,A,K]
  by_cases hk : keep h'
  · simp only [ite_eq_left hk]
    rw [two_root_factorial_product p a.val]
    ac_rfl
  · simp only [ite_eq_right hk,mul_zero]

/-- The existing printed positive exterior density is exactly the original
labelled uncapped kernel with the physical Jacobian and both slot factorials. -/
theorem printed_ordered_exterior_eq_uncapped {n k1 k2 : ℕ} (p : SlotPattern (k1+k2))
    (h d : Fin (Fintype.card (Vertex p)+1) → ℕ) (g : ℕ)
    (x : PositiveLengths (Fintype.card p.Edge))
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k) :
    let U : Finset _ := {selectedRoots p 0, selectedRoots p 1}
    (∑' t : ExteriorInner n p,
      printedNNTerm F g n k1 k2 (h ∘ selectedRoots p) (d ∘ selectedRoots p)
        R S hR hS j k hj hk f q (.inl ⟨p,t⟩) x) =
      ((∏ e, ENNReal.ofReal (x.val e)) *
        (((k1.factorial : ℝ≥0∞) * (k2.factorial : ℝ≥0∞))⁻¹)) *
        (ENNReal.ofReal (cuspVolume G g n))⁻¹ *
        ∑' a : (Fin (Fintype.card (Vertex p)+1)→ℕ) × (Fin n→Fin (Fintype.card (Vertex p)+1)),
          if (∀ i∈U,a.1 i=h i) ∧ (∀ i∈U,cutCuspHistogram a.2 i=d i) then
            uncappedPositiveKernel F g p a (Equiv.refl _) x R S hR hS j k hj hk f q
          else 0 := by
  simpa only [ite_true] using
    printed_ordered_exterior_filtered_eq_uncapped F p h d g x R S hR hS j k hj hk f q (fun _ => True)

end WP.V5.Stage1.PairKernelFold
