import Papers.WP.Proof.Local.TwoRootOriginalNonleading.CatalogueReadout
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.RankCatalogue
import Papers.WP.Proof.Local.TwoRootOriginalNonleading.Source
import Papers.WP.Proof.Local.GlobalDisjointPairWP.SourceLabels

/-! Exact WP integration of the complete catalogue for the original nonleading two-root locus. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

namespace WP.V5.Stage1.PairKernelLimit

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.TupleIntegral
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.RawFibre WP.V5.ActualSignedFibre WP.V5.ActualCutFibres WP.V5.GenuineChildCut
open WP.V5.SourceSlotRealization WP.V5.CutEdgeReindex
open WP.V5.Stage1.TwoRootSkeleton WP.V5.Stage1.PairKernelUpper WP.V5.Stage1.JointPositiveKernel
open WP.V5.Stage1.GlobalPairWP WP.V5.Stage1.LeadingLimit WP.V5.Stage1.TrueCutRecording

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S0.typeSource g n st).toOriginal L hL (toModuli rho)) =
      signedFibre (representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

private def twistWeight {r : ℕ} (x : PositiveLengths r) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (x.val i)

private theorem measurable_twistWeight (r : ℕ) : Measurable (@twistWeight r) :=
  Finset.measurable_prod _
    (fun i _ => ((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)

private def rootSlotWeight (k₁ k₂ : ℕ) : ℝ≥0∞ :=
  ((k₁.factorial : ℝ≥0∞) * (k₂.factorial : ℝ≥0∞))⁻¹

private def physicalNonleadingChild {m n r : ℕ} (T : MulticurveTopology.{u, v, w, z} G H)
    (M : ℕ) (R Q : ℝ) (j k : ℕ) (f : BorelWindowTest R j) (q : BorelWindowTest Q k)
    (o : T.Orbit m n r) (x : PositiveLengths r) : ℝ≥0∞ :=
  ∫⁻ Y : PieceTuple (G := G) (T.cut o) x.val,
    OrderedPairCut.nonleadingPairObservable W0 S0 (T.cut o) (T.cut_stable o) M R Q j k
      (fun a => ENNReal.ofReal (extendWindowTest f.val a))
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
      (fun a => ENNReal.ofReal (extendWindowTest q.val a))
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal ⟨x,Y⟩
      ∂pieceWP (G := G) (T.cut o) x.val

private abbrev NonleadingAllocation (n : ℕ) {a b : ℕ} (p : SlotPattern (a + b)) :=
  (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p)+1))

variable (T : MulticurveTopology.{u, v, w, z} G H) (g n M : ℕ) (hLarge : 2 * (M + 2) < g)
  (B R Q : ℝ) (hR : 0 ≤ R) (hQ : 0 ≤ Q) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
  (f : BorelWindowTest R j) (q : BorelWindowTest Q k)

private def allocationBoxIntegral (r a b : ℕ) : ℝ≥0∞ :=
  ∑ p : SlotPattern (a + b), ∑' A : NonleadingAllocation n p,
    ∑ e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p)),
      ∫⁻ x : PositiveLengths r,
        nonleadingAllocationKernel F g M p A e x R Q hR hQ j k hj hk f q * twistWeight x
        ∂positiveLengthMeasure.restrict (physicalBox r B)

set_option maxHeartbeats 5500000 in
-- The fixed-rank integration elaborates the original dependent cusp and root labels.
include hF hLarge in
private theorem original_nonleading_rank_integral_eq (r : ℕ) :
    (∑ o : T.Orbit g n r, T.coefficient o *
      ∫⁻ x : PositiveLengths r, physicalNonleadingChild W0 S0 T M R Q j k f q o x * twistWeight x
        ∂positiveLengthMeasure.restrict (physicalBox r B)) =
    ∑ a ∈ Finset.range (M+3), ∑ b ∈ Finset.range (M+3),
      rootSlotWeight a b * allocationBoxIntegral F g n M B R Q hR hQ j k hj hk f q r a b := by
  classical
  let μ := positiveLengthMeasure.restrict (physicalBox r B)
  let V (o : T.Orbit g n r) (x : PositiveLengths r) :=
    physicalNonleadingChild W0 S0 T M R Q j k f q o x
  let K (a b : ℕ) (x : PositiveLengths r) :=
    ∑' p : SlotPattern (a + b), ∑' A : NonleadingAllocation n p,
      ∑' e : Fin r ≃ Fin (Fintype.card (SlotPattern.Edge p)),
        nonleadingAllocationKernel F g M p A e x R Q hR hQ j k hj hk f q
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  have h11 : (g,n) ≠ (1,1) := by intro h; have he := congrArg Prod.fst h; change g = 1 at he; omega
  have h20 : (g,n) ≠ (2,0) := by intro h; have he := congrArg Prod.fst h; change g = 2 at he; omega
  have hV (o : T.Orbit g n r) : Measurable (V o) :=
    (PairShape.actual_descriptor_nonleading_pair_window_disintegration A hc W0 S0 (T.cut o) B
      (sourceCuspEquiv W0 g n hs) (T.cut_stable o) hs (sourceCuspEquiv_labels W0 g n hs)
      h11 h20 (T.cut_connected o) (T.cut_euler o) M R Q j k _
      (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal _
      (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal).2.1
  have hK (a b : ℕ) : Measurable (fun x => K a b x * twistWeight x) :=
    (Measurable.tsum (fun p => Measurable.tsum (fun A => Measurable.tsum (fun e =>
      measurable_nonleading_allocation_kernel W0 S0 F hF g M p A e R Q hR hQ j k hj hk f q)))).mul
      (measurable_twistWeight r)
  have hKc (a b : ℕ) : Measurable (fun x => rootSlotWeight a b * (K a b x * twistWeight x)) :=
    measurable_const.mul (hK a b)
  have hWeighted (o : T.Orbit g n r) :
      Measurable (fun x : PositiveLengths r => T.coefficient o * (V o x * twistWeight x)) :=
    measurable_const.mul ((hV o).mul (measurable_twistWeight r))
  calc
    _ = ∫⁻ x : PositiveLengths r, (∑ o, T.coefficient o * V o x) * twistWeight x ∂μ := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [lintegral_finsetSum Finset.univ (fun o _ => hWeighted o)]
      exact Finset.sum_congr rfl
        (fun o _ => (lintegral_const_mul _ ((hV o).mul (measurable_twistWeight r))).symm)
    _ = ∫⁻ x : PositiveLengths r, ∑ a ∈ Finset.range (M+3), ∑ b ∈ Finset.range (M+3),
        rootSlotWeight a b * (K a b x * twistWeight x) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [] with x
      have hRead := actual_nonleading_catalogue_wp_eq_joint_kernels W0 S0 F hF (n := n) g M x R Q
        hR hQ j k hj hk f q T hLarge
      simp_rw [WP.V5.Stage1.OrderedPairCut.nonleadingPairObservableOnRepresentative_eq
        W0 S0 _ _ M R Q j k
        (fun a => ENNReal.ofReal (extendWindowTest f.val a))
        (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal
        (fun a => ENNReal.ofReal (extendWindowTest q.val a))
        (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal] at hRead
      simpa only [Finset.sum_mul, mul_assoc, V, physicalNonleadingChild, rootSlotWeight, K]
        using congrArg (fun v => v * twistWeight x) hRead
    _ = _ := by
      rw [lintegral_finsetSum _ (fun a _ => Finset.measurable_sum _ (fun b _ => hKc a b))]
      apply Finset.sum_congr rfl
      intro a _
      rw [lintegral_finsetSum _ (fun b _ => hKc a b)]
      apply Finset.sum_congr rfl
      intro b _
      rw [lintegral_const_mul _ (hK a b)]
      apply congrArg (fun v : ℝ≥0∞ => rootSlotWeight a b * v)
      simpa only [allocationBoxIntegral, tsum_fintype, K, μ, twistWeight] using
        (integral_nonleading_joint_kernel_sum W0 S0 F hF g M B R Q hR hQ j k hj hk f q
          (n := n) (r := r) (k1 := a) (k2 := b))

set_option maxHeartbeats 5500000 in
-- The source identity reindexes each dependent graph integral at its physical rank.
include hF in
/-- The whole original nonleading WP observable equals its independent joint
allocation integral, with the original two root factorials. Contributions
at a physical rank use the exact orientated stabilizer factor and twist volume. -/
theorem original_nonleading_disjoint_window_integral_eq_kernels
    (T : MulticurveTopology.{u, v, w, z} G H) (g n : ℕ) (hs : WP.Stable g n)
    (R S : ℝ) (hR : 0 ≤ R) (hS : 0 ≤ S) (j k : ℕ) (hj : 0 < j) (hk : 0 < k)
    (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (hLarge : 2 * (DisjointSourceWindow.pairRootCap R S j k + 2) < g) :
    Measurable (originalWPNonleadingDisjointWindowSum A hc (hstable := hs) W0 R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a))) ∧
    (∫⁻X,originalWPNonleadingDisjointWindowSum A hc (hstable := hs) W0 R S j k
      (fun a=>ENNReal.ofReal (extendWindowTest f.val a))
      (fun a=>ENNReal.ofReal (extendWindowTest q.val a)) X ∂G.wpMeasure g n (fun _=>0)) =
      ∑k1∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
        ∑k2∈Finset.range (DisjointSourceWindow.pairRootCap R S j k+3),
          ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹*
            ∑p : SlotPattern (k1+k2),
              ∫⁻x : PositiveLengths (Fintype.card (SlotPattern.Edge p)),
                (∑'a : (Fin (Fintype.card (Vertex p)+1)→ℕ)×(Fin n→Fin (Fintype.card (Vertex p)+1)),
                  nonleadingAllocationKernel F g (DisjointSourceWindow.pairRootCap R S j k) p a
                    (Equiv.refl _) x R S hR hS j k hj hk f q)*∏i,ENNReal.ofReal (x.val i)
                  ∂positiveLengthMeasure.restrict
                    (physicalBox (Fintype.card (SlotPattern.Edge p))
                      (DisjointSourceWindow.pairCurveWindow R S j k)) := by
  classical
  have h11 : (g,n) ≠ (1,1) := by intro h; have he := congrArg Prod.fst h; change g = 1 at he; omega
  have h20 : (g,n) ≠ (2,0) := by intro h; have he := congrArg Prod.fst h; change g = 2 at he; omega
  obtain ⟨hMeas, hSource⟩ := original_nonleading_disjoint_window_wp_formula A T hc
    (sourceCuspEquiv W0 g n hs) hs W0 S0 (sourceCuspEquiv_labels W0 g n hs) h11 h20 R S j k _
    (measurable_extendWindowTest f.val f.property.1).ennreal_ofReal _
    (measurable_extendWindowTest q.val q.property.1).ennreal_ofReal
  let M := DisjointSourceWindow.pairRootCap R S j k
  let B := DisjointSourceWindow.pairCurveWindow R S j k
  let d (r : ℕ) : ℝ≥0∞ := (r.factorial : ℝ≥0∞)⁻¹
  let K (r a b : ℕ) := allocationBoxIntegral F g n M B R S hR hS j k hj hk f q r a b
  refine ⟨hMeas, hSource.trans ?_⟩
  change (∑ r ∈ Finset.range (2 * (M + 2)+1), d r * ∑ o : T.Orbit g n r, T.coefficient o *
    ∫⁻ x : PositiveLengths r, physicalNonleadingChild W0 S0 T M R S j k f q o x * twistWeight x
      ∂positiveLengthMeasure.restrict (physicalBox r B)) = _
  calc
    _ = ∑ r ∈ Finset.range (2 * (M + 2)+1), d r * ∑ a ∈ Finset.range (M+3),
          ∑ b ∈ Finset.range (M+3), rootSlotWeight a b * K r a b := by
      apply Finset.sum_congr rfl
      intro r _
      exact congrArg (fun v : ℝ≥0∞ => d r * v)
        (original_nonleading_rank_integral_eq W0 S0 F hF T g n M hLarge B R S hR hS j k hj hk f q r)
    _ = ∑ a ∈ Finset.range (M+3), ∑ b ∈ Finset.range (M+3), rootSlotWeight a b *
        ∑ r ∈ Finset.range (2 * (M + 2)+1), d r * K r a b := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro r _
      ac_rfl
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply congrArg (fun v : ℝ≥0∞ => rootSlotWeight a b * v)
      dsimp only [K, d, allocationBoxIntegral, twistWeight]
      rw [original_nonleading_bounded_rank_integrals F g M n B R S hR hS j k hj hk f q]
      apply Finset.sum_congr rfl
      intro p _
      exact (canonical_nonleading_allocation_integral W0 S0 F hF p B R S hR hS j k hj hk f q).symm

end WP.V5.Stage1.PairKernelLimit
