import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierCountAllocation
import Papers.WP.Proof.Local.OriginalPatternCompleteKernel.Native
import Papers.WP.Proof.Local.ActualOrbitalRankless.Kernel
import Papers.WP.Proof.Combinatorics.CutBoundary.Volume

/-! Compare the native complete positive-boundary product with the
literal Huang pattern density. All individually labelled cusp maps
and every positive physical self- or exterior edge are retained. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
namespace WP.V5.Spectral.OriginalCarrierKernel

open WP WP.External WP.Critical WP.V5.Local WP.V5.SourceSlotRealization
open WP.V5.ExteriorSource WP.V5.Stage1.RootedGenus WP.V5.RootFunctional
open WP.V5.Stage1.CarrierCount WP.V5.GenuineChildCut
open WP.V5.RootRegularity
open scoped BigOperators

variable {P : PsiTheory} (G : WeilPeterssonGeometry.{u, v} P) {k g n h a : ℕ}

open scoped _root_.Classical in
private abbrev asHuang (p : SlotPattern k) := slotPatternEquivCarrierPattern k p

open scoped _root_.Classical in
theorem native_slots_eq_huang (p : SlotPattern k) (y : p.Edge → ℝ) :
    p.slotLengths y = (asHuang p).slotLengths y := by
  funext i
  unfold SlotPattern.slotLengths
  split
  · rename_i hi
    have hpair := (asHuang p).edgeOfSlot_pair
      ⟨hi.choose, hi.choose_spec.1⟩ hi.choose_spec.2
    exact (congrArg y hpair).symm
  · rename_i hi
    have hUnpaired : i ∈ (asHuang p).unpaired := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _, fun hm =>
        let ⟨s, hs, hsi⟩ := Finset.mem_biUnion.mp hm
        hi ⟨s, hs, hsi⟩⟩
    exact (congrArg y ((asHuang p).edgeOfSlot_unpaired ⟨i, hUnpaired⟩)).symm

set_option maxHeartbeats 0 in
-- The proof compares the physical boundary kernel with the reindexed slot sum.
open scoped _root_.Classical in
private theorem original_exterior_block_volume (p : SlotPattern k)
    (q : ComplementaryAllocation (asHuang p) g n h a) (b : Block p)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    wpVolume G (q.genus b) (q.cusps b + b.val.card)
      (carrierBoundaryLengths (q.cusps b) (fun i => x ((blockEnum p b i).val))) =
    wpVolume G (q.genus b) (q.cusps b + b.val.card) (complementaryBoundaryLengths q b x) := by
  let d : Fin b.val.card ≃ b.val := (b.val.orderIsoOfFin rfl).toEquiv
  let e : Fin b.val.card ≃ Fin b.val.card := (blockEnum p b).trans d.symm
  let q' : Fin (q.cusps b + b.val.card) ≃ Fin (q.cusps b + b.val.card) :=
    (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) e)).trans finSumFinEquiv
  have hb : Stable (q.genus b) (q.cusps b + b.val.card) := by
    have hq := q.property.2.2 b
    unfold ComplementaryAllocation.genus ComplementaryAllocation.cusps at *
    unfold Stable
    omega
  have hB : ∀ i, 0 ≤ complementaryBoundaryLengths q b x i := by
    intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp [complementaryBoundaryLengths]
    · simpa only [complementaryBoundaryLengths, Fin.append_right]
      using hx (b.val.orderEmbOfFin rfl j)
  have hV := WP.V5.Stage1.CutBoundary.actual_wp_volume_reindex P G
    (q.genus b) _ _ (complementaryBoundaryLengths q b x) q' hb hB
  convert hV using 2
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [q', carrierBoundaryLengths, complementaryBoundaryLengths]
  · simp only [Function.comp_apply, q', Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd,
      Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right, carrierBoundaryLengths,
        Fin.append_right,
      complementaryBoundaryLengths]
    change x ((blockEnum p b j).val) = x (d (d.symm (blockEnum p b j))).val
    rw [d.apply_symm_apply]

set_option maxHeartbeats 0 in
-- The proof compares the physical boundary kernel with the reindexed slot sum.
open scoped _root_.Classical in
private theorem exterior_weight_eq_huang (p : SlotPattern k)
    (E : ExteriorAllocation p g n h a) (y : PositiveLengths (Fintype.card p.Edge)) :
    let q := exteriorEquivHuang p g n h a E
    let x := (sourceRootLengths p y).val
    (wpVolume G h (a + k) (carrierBoundaryLengths a x) *
      exteriorWeight (G := G) p g h a E y) / cuspVolume G g n =
       labeledBoundaryWeight G q x := by
  dsimp only
  let q := exteriorEquivHuang p g n h a E
  let x := (sourceRootLengths p y).val
  change _ = labeledBoundaryWeight G q x
  unfold exteriorWeight labeledBoundaryWeight
  have hexterior :
      (∏ b : Block p, wpVolume G (E.val.1 b) (E.val.2 b + b.val.card)
        (carrierBoundaryLengths (E.val.2 b) (fun i => x ((blockEnum p b i).val)))) =
      ∏ b : (asHuang p).Block, wpVolume G (q.genus b) (q.cusps b + b.val.card)
        (complementaryBoundaryLengths q b x) := by
    apply Finset.prod_congr rfl
    intro b _
    exact original_exterior_block_volume G p q b x
      (fun i => ((sourceRootLengths p y).property i).le)
  change (wpVolume G h (a + k) (carrierBoundaryLengths a x) *
    (((n.factorial : ℝ) / ((a.factorial : ℝ) * (∏ b : Block p, ((E.val.2 b).factorial : ℝ)))) *
       (∏ b : Block p, wpVolume G (E.val.1 b) (E.val.2 b + b.val.card)
         (carrierBoundaryLengths (E.val.2 b) (fun i => x ((blockEnum p b i).val)))))) /
    cuspVolume G g n = _
  rw [hexterior]
  simp only [Nat.cast_prod]
  change _ = ((n.factorial : ℝ) /
    ((a.factorial : ℝ) * (∏ b : Block p, ((E.val.2 b).factorial : ℝ)))) *
    (wpVolume G h (a + k) (carrierBoundaryLengths a x) *
      ∏ b : (asHuang p).Block, wpVolume G (q.genus b) (q.cusps b + b.val.card)
         (complementaryBoundaryLengths q b x)) / cuspVolume G g n
  ring


set_option maxHeartbeats 0 in
-- The proof compares the physical boundary kernel with the reindexed slot sum.
open scoped _root_.Classical in
/-- The actual full native positive-boundary cut kernel is the literal J.13
kernel with its one physical Jacobian. All original cusp labellings,
self-pair multiplicities and stable exterior genera are preserved. -/
theorem native_critical_boundary_kernel_J13 (p : SlotPattern k) (hs : Stable h (a + k))
    (y : PositiveLengths (Fintype.card p.Edge)) :
    let H := slotPatternEquivCarrierPattern k p
    let x := (sourceRootLengths p y).val
    actualCarrierKernel G H g n h a x =
      (∏ i, y.val i) * (jointKernel P G (skeleton p) {root p} (fun _ => h)
        (fun _ => a) g n y.val / cuspVolume G g n) := by
  let H := asHuang p
  let x := (sourceRootLengths p y).val
  let Y : H.Edge → ℝ := fun e => y.val (edgeLab p e)
  have hLengths : x = H.slotLengths Y := native_slots_eq_huang p Y
  have hJac : H.jacobian x = ∏ i, y.val i := by
    rw [hLengths, H.jacobian_slotLengths]
    exact Equiv.prod_comp (edgeLab p) y.val
  let _ : Finite (ExteriorAllocation p g n h a) := finiteExteriorAllocation p g n h a hs
  let _ : Fintype (ExteriorAllocation p g n h a) := Fintype.ofFinite _
  have hVol := WP.V5.PatternComplete.complete_native_volume_kernel p G g h a hs y (n := n)
  change actualCarrierKernel G H g n h a x = _
  unfold actualCarrierKernel
  rw [← Finset.mul_sum, hJac]
  congr 1
  change (∑ q : ComplementaryAllocation H g n h a, labeledBoundaryWeight G q x) = _
  rw [show jointKernel P G (skeleton p) {root p} (fun _ => h) (fun _ => a) g n y.val =
    ∑ E : ExteriorAllocation p g n h a,
      wpVolume G h (a + k) (carrierBoundaryLengths a x) * exteriorWeight (G := G) p g h a E y
        from hVol]
  rw [Finset.sum_div, ← Equiv.sum_comp (exteriorEquivHuang p g n h a)]
  exact Finset.sum_congr rfl (fun E _ => (exterior_weight_eq_huang G p E y).symm)

end WP.V5.Spectral.OriginalCarrierKernel
