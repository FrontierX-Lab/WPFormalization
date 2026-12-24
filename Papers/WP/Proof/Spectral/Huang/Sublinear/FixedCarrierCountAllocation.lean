import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Sum
import Papers.WP.Proof.Spectral.Huang.Sublinear.ActualCarrierTails

/-! The complete genuine cusp-label catalogue at zero lengths uses the
same allocation and weight as Huang's unfiltered pattern sum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CarrierCount

open WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization WP.V5.SourceLabels
open WP.V5.Spectral WP.V5.ExteriorSource WP.V5.Stage1.RootedGenus
open scoped Classical BigOperators

universe u v

/-- The identical slot pairs and exterior blocks in the two source presentations. -/
def slotPatternEquivCarrierPattern (k : ℕ) : SlotPattern k ≃ CarrierPattern k where
  toFun p := ⟨(p.pairs, p.blocks), p.pair_card, p.block_nonempty, p.hasExterior,
    p.pairs_disjoint, p.blocks_disjoint, p.pair_block_disjoint, p.covers⟩
  invFun p := ⟨p.pairs, p.blocks, p.property.1, p.property.2.2.1, p.property.2.1,
    p.property.2.2.2.1, p.property.2.2.2.2.1, p.property.2.2.2.2.2.1,
    p.property.2.2.2.2.2.2⟩
  left_inv := by intro p; cases p; rfl
  right_inv := by rintro ⟨⟨_, _⟩, _⟩; rfl

/-- No extra symmetry factor occurs: both allocations use the same
unlabelled blocks, original total cusp count and Euler genus constraint. -/
def exteriorEquivHuang {k : ℕ} (p : SlotPattern k) (g n h a : ℕ) :
    ExteriorAllocation p g n h a ≃ ComplementaryAllocation (slotPatternEquivCarrierPattern k p) g n h a :=
  (Equiv.refl _).subtypeEquiv (by
    intro q
    change p.AdmissibleAllocation g n h a q.1 q.2 ↔
      (∑ b : Block p, q.2 b) + a = n ∧
      (∑ b : Block p, q.1 b) + h + k = g + p.pairs.card + p.blocks.card ∧
      ∀ b : Block p, 3 ≤ 2 * q.1 b + q.2 b + b.val.card
    have hcast : (∑ b : Block p, (q.1 b : ℤ)) = ((∑ b : Block p, q.1 b : ℕ) : ℤ) := by
      exact_mod_cast (rfl : (∑ b : Block p, q.1 b) = ∑ b : Block p, q.1 b)
    unfold SlotPattern.AdmissibleAllocation
    simp only [SlotPattern.selfPairs, SlotPattern.exteriorCount, hcast]
    constructor
    · rintro ⟨hc, hg, hs⟩
      exact ⟨hc, by omega, fun b => by have hb := hs b; omega⟩
    · rintro ⟨hc, hg, hs⟩
      exact ⟨hc, by omega, fun b => by have hb := hs b; omega⟩)

private theorem zero_volume_product {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {n r : ℕ} (D : MulticurveCutData n r) :
    D.volumeProduct G (fun _ => 0) =
      ∏ v, cuspVolume G (D.genus v) (D.boundaryCount v) := by
  unfold MulticurveCutData.volumeProduct
  apply Finset.prod_congr rfl
  intro c _
  have hL : D.boundaryLengths (fun _ => 0) c = fun _ => 0 := by
    funext i
    unfold MulticurveCutData.boundaryLengths
    split <;> rfl
  rw [hL]
  rfl

private theorem labelled_vertex_zero_volume {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k g n h a : ℕ} (p : SlotPattern k) (hr : WP.Stable h (a + k))
    (z : VertexAllocation p g n h a) (sigma : WP.V5.PatternComplete.HistogramLabels p g n h a z) :
    let E := exteriorEquivHuang p g n h a ((exteriorAllocationEquiv p g n h a hr) z)
    ((skeleton p).cutData z.val.1 sigma.val).volumeProduct G (fun _ => 0) =
      cuspVolume G h (a + k) * ∏ b, cuspVolume G (E.genus b) (E.cusps b + b.val.card) := by
  dsimp only
  let D := (skeleton p).cutData z.val.1 sigma.val
  have hs (v : Fin (Fintype.card (Vertex p))) : cutCuspHistogram sigma.val v = z.val.2 v :=
    congrArg (fun q => q v) sigma.property
  have hd (v : Fin (Fintype.card (Vertex p))) :
      D.boundaryCount v = (skeleton p).degree v + z.val.2 v := by
    rw [CutSkeleton.boundaryCount_cuspHistogram, hs, Nat.add_comm]
  rw [zero_volume_product]
  let val (v : Fin (Fintype.card (Vertex p))) := cuspVolume G (D.genus v) (D.boundaryCount v)
  change (∏ v, val v) = _
  rw [← Finset.mul_prod_erase Finset.univ val (Finset.mem_univ (root p)), prod_outside_blocks p]
  congr 1
  · dsimp only [val]
    rw [hd, WP.V5.GlobalAllocation.source_root_degree, z.property.2.1, Nat.add_comm]
    exact congrArg (fun j => cuspVolume G j (a + k)) z.property.1
  · apply Finset.prod_congr rfl
    intro b _
    dsimp only [val]
    rw [hd, exterior_degree, Nat.add_comm]
    rfl

private theorem label_volume_fibre {P : PsiTheory} (G : WeilPeterssonGeometry.{u,v} P)
    {k g n h a : ℕ} (p : SlotPattern k) (hr : WP.Stable h (a + k))
    (z : VertexAllocation p g n h a) :
    (∑ sigma : WP.V5.PatternComplete.HistogramLabels p g n h a z,
      ((skeleton p).cutData z.val.1 sigma.val).volumeProduct G (fun _ => 0) / cuspVolume G g n) =
      (exteriorEquivHuang p g n h a ((exteriorAllocationEquiv p g n h a hr) z)).labeledWeight G := by
  let E := exteriorEquivHuang p g n h a ((exteriorAllocationEquiv p g n h a hr) z)
  have hc : (Fintype.card (WP.V5.PatternComplete.HistogramLabels p g n h a z) : ℝ) =
      (n.factorial : ℝ) / (∏ v, ((z.val.2 v).factorial : ℝ)) := by
    rw [Fintype.card_subtype]
    exact cutCuspLabels_card_real n _ (vertexHistogram p g h a z) (vertexHistogram_sum p g h a z)
  have hp : ((z.val.2 (root p)).factorial : ℝ) *
      (∏ b : Block p, ((z.val.2 (outer p b)).factorial : ℝ)) =
      ∏ v, ((z.val.2 v).factorial : ℝ) := by
    rw [← prod_outside_blocks p (fun v => ((z.val.2 v).factorial : ℝ))]
    exact Finset.mul_prod_erase (Finset.univ : Finset (Fin (Fintype.card (Vertex p))))
      (fun v => ((z.val.2 v).factorial : ℝ)) (Finset.mem_univ (root p))
  rw [← hp, z.property.2.1] at hc
  simp only [labelled_vertex_zero_volume G p hr z, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc]
  unfold ComplementaryAllocation.labeledWeight ComplementaryAllocation.cusps
  have hfields : E.val.2 = fun b => z.val.2 (outer p b) := rfl
  rw [show (exteriorEquivHuang p g n h a ((exteriorAllocationEquiv p g n h a hr) z)).val.2 =
    fun b => z.val.2 (outer p b) from hfields]
  simp only [Nat.cast_prod]
  exact (mul_div_assoc _ _ _).symm

/-- The normalized original zero-length volume over every complete
individually labelled cusp map is exactly the Huang unfiltered sum. -/
theorem fixed_type_zero_volume_assignments_eq_huang {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) {k g n h a : ℕ} (p : SlotPattern k)
    (hr : WP.Stable h (a + k)) :
    (∑ z : RootCuspAssignments p g h a (n := n),
      ((skeleton p).cutData z.val.val.1 z.val.val.2).volumeProduct G (fun _ => 0) /
        cuspVolume G g n) =
      ∑ z : ComplementaryAllocation (slotPatternEquivCarrierPattern k p) g n h a, z.labeledWeight G := by
  let _ : Fintype (VertexAllocation p g n h a) := Fintype.ofFinite _
  let _ : Fintype (LabelledVertexAllocation p g h a (n := n)) :=
    inferInstanceAs (Fintype (Σ z : VertexAllocation p g n h a,
      WP.V5.PatternComplete.HistogramLabels p g n h a z))
  let e := (exteriorAllocationEquiv p g n h a hr).trans (exteriorEquivHuang p g n h a)
  rw [← Equiv.sum_comp (labelledAssignmentEquiv p g h a (n := n))]
  change (∑ z : Σ z : VertexAllocation p g n h a, WP.V5.PatternComplete.HistogramLabels p g n h a z,
    ((skeleton p).cutData z.1.val.1 z.2.val).volumeProduct G (fun _ => 0) / cuspVolume G g n) = _
  rw [Fintype.sum_sigma, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl (fun z _ => label_volume_fibre G p hr z)

end WP.V5.Stage1.CarrierCount
