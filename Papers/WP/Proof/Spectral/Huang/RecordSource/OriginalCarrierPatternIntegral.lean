import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalCarrierFiniteKernel
import Papers.WP.Proof.Local.NonsimplePatternMean.Kernel
import Papers.WP.Proof.Local.SourceWPOuterAssembly.CasesIntegral

/-! Integrate the same actual native root density on the literal
positive physical edge variables of (J.15). -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w
namespace WP.V5.Spectral.OriginalCarrierKernel

open WP WP.External WP.External.HyperbolicPacking Set MeasureTheory
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.V5.CutEdgeReindex WP.V5.SourceSlotRealization
open WP.V5.Stage1.CarrierCount WP.V5.RootRegularity WP.V5.NonsimplePatternMean
open WP.V5.OuterAssembly
open scoped BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  {A : AmbientRealization H} {hcA : CompleteAmbient A} {SB : SourceBundle A hcA}
  (W : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  {k g n h a : ℕ}

open scoped _root_.Classical in
private theorem every_physical_edge_has_slot (p : CarrierPattern k) :
    Function.Surjective p.edgeOfSlot := by
  intro e
  rcases e with A | i
  · exact ⟨p.pairRepresentative A, p.edgeOfSlot_pair A (Finset.min'_mem _ _)⟩
  · exact ⟨i.val, p.edgeOfSlot_unpaired i⟩

set_option maxHeartbeats 0 in
-- The proof identifies the original integral using the dependent edge indexing.
open scoped _root_.Classical in
include N in
/-- Exact original fixed-type density integral on each physical pattern.
The actual intrinsic filling support justifies removing the intermediate
coordinate box, with the genuine finite Lebesgue reindexing. -/
theorem native_pattern_integral_eq_original_J15 (p : SlotPattern k)
    (hs : Stable h (a + k)) (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    let Q := slotPatternEquivCarrierPattern k p
    (∫ y, patternDensity M p h a hs f T g n y
      ∂orderedLengthMeasure (Fintype.card p.Edge) (2 * T)) =
    ∫ y in {y : Q.Edge → ℝ | ∀ e, 0 < y e},
      huangCarrierFibre G M h a k hs (Q.slotLengths y) f T *
        actualCarrierKernel G Q g n h a (Q.slotLengths y) := by
  let Q := slotPatternEquivCarrierPattern k p
  let r := Fintype.card p.Edge
  let E : (Fin r → ℝ) ≃ᵐ (Q.Edge → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) (edgeLab p)).symm
  have hE (y : Fin r → ℝ) (e : Q.Edge) : E y e = y (edgeLab p e) := rfl
  let S : Set (Q.Edge → ℝ) := {y | ∀ e, 0 < y e}
  let S₀ : Set (Fin r → ℝ) := {y | ∀ e, 0 < y e}
  have hPre : E ⁻¹' S = S₀ := by
    ext y
    change (∀ e, 0 < E y e) ↔ ∀ i, 0 < y i
    simp_rw [hE]
    constructor
    · intro hy i
      obtain ⟨e, he⟩ := (edgeLab p).surjective i
      exact he ▸ hy e
    · intro hy e
      exact hy (edgeLab p e)
  have hE_m : MeasurePreserving E (volume.restrict S₀) (volume.restrict S) := by
    have h := MeasurePreserving.symm _
      (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) (edgeLab p))
    rw [← hPre]
    exact h.restrict_preimage_emb E.measurableEmbedding S
  have hSub : MeasurePreserving (Subtype.val : PositiveLengths r → Fin r → ℝ)
      positiveLengthMeasure (volume.restrict S₀) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe (measurableSet_positive_lengths r) volume⟩
  let F (y : Q.Edge → ℝ) :=
    huangCarrierFibre G M h a k hs (Q.slotLengths y) f T *
      actualCarrierKernel G Q g n h a (Q.slotLengths y)
  have hSlots (y : PositiveLengths r) : (sourceRootLengths p y).val = Q.slotLengths (E y.val) := by
    change p.slotLengths (fun e => y.val (edgeLab p e)) = _
    rw [show (fun e => y.val (edgeLab p e)) = E y.val from funext (fun e => (hE y.val e).symm)]
    exact native_slots_eq_huang p (E y.val)
  have hPoint (y : PositiveLengths r) : patternDensity M p h a hs f T g n y = F (E y.val) := by
    have hK := native_critical_boundary_kernel_J13 G (g := g) (n := n) p hs y
    dsimp only at hK
    unfold patternDensity patternAverage F
    rw [← hSlots y, hK]
    ring
  have hSupport (y : PositiveLengths r) (hy : y ∉ physicalBox r (2 * T)) :
      patternDensity M p h a hs f T g n y = 0 := by
    have hk : 1 ≤ k := WP.V5.OriginalLeadingPattern.pattern_order_pos p
    have hm : ∀ e, 0 < E y.val e := fun e => (hE y.val e).symm ▸ y.property (edgeLab p e)
    obtain ⟨_, _, hIntrinsic⟩
      := WP.V5.Stage1.NonsimpleFunctional.Classical.intrinsic_fibre_source W Slices M N
    change ¬ ∀ i, y.val i ≤ 2 * T at hy
    obtain ⟨i, hi⟩ := not_forall.mp hy
    obtain ⟨j, hj⟩ := every_physical_edge_has_slot Q ((edgeLab p).symm i)
    have hlength : y.val i = Q.slotLengths (E y.val) j := by
      unfold CarrierPattern.slotLengths
      rw [hj, hE, Equiv.apply_symm_apply]
    have hsum : 2 * T < ∑ b, Q.slotLengths (E y.val) b :=
      (lt_of_not_ge hi).trans_le (hlength ▸ Finset.single_le_sum
        (f := Q.slotLengths (E y.val)) (fun b _ => (Q.slotLengths_positive _ hm b).le)
          (Finset.mem_univ j))
    have hz := ((hIntrinsic h a k hs hk f T B hf).2 _ (Q.slotLengths_positive _ hm)).2.2.1 hsum
    rw [hPoint y]
    exact mul_eq_zero_of_left hz _
  change (∫ y in physicalBox r (2 * T), patternDensity M p h a hs f T g n y
    ∂positiveLengthMeasure) = ∫ y, F y ∂volume.restrict S
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hSupport]
  simp_rw [hPoint]
  exact (hSub.integral_comp (MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r))
    (F ∘ E)).trans (hE_m.integral_comp' F)

end WP.V5.Spectral.OriginalCarrierKernel
