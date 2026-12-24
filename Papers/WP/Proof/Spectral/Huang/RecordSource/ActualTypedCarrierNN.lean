import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierShapeLaw
import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierMatching
import Papers.WP.Proof.Local.ActualOrbitalRankless.Kernel
import Papers.WP.Proof.Local.ActualOrbitalPhysical.Rank
import Papers.WP.Proof.Local.ActualOrbitalTypeBudget.Budget
import Papers.WP.Proof.Local.ActualOrbitalExpanded.Measurable

/-! Sum the genuine disintegrations of the selected physical type and
remove the actual ordering multiplicities. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP.External WP.External.HyperbolicPacking WP.Critical
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Stage1.CoherentLift WP.V5.GenuineChildCut WP.V5.CutEdgeReindex
open WP.V5.Local.BorderedWP WP.V5.Stage1.TrueCutRecording
open WP.V5.OrbitalVolume WP.V5.OrbitalExpanded WP.V5.RootRegularity
open WP.V5.OrbitalPhysical WP.V5.OrbitalTypeBudget
open WP.V5.SourceLabels WP.V5.GlobalAllocation WP.V5.SourceSlotRealization
open WP.V5.Stage1.RootedGenus WP.V5.RootCuspClass
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB) (Slices : ClassicalBorderedSlices W₀)
  (M : HuangBorderedModuliFamily.{u, v, w} G) (N : NativeBorderedFamilySource Slices M)
  (Top : MulticurveTopology.{u, v, w, z} G H) {g n : ℕ}

open scoped _root_.Classical in
private def selectedSourceNN
    (beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      WP.Geometry.HyperbolicCusps.ParabolicCuspClass
        (chosenSourceLift (A.model g n X).surface).group)
    (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  originalTypedCarrierOrbitalNN (A.model g n X) (hcA g n X)
    (chosenSourceLift (A.model g n X).surface) (beta X) h a k f T

set_option maxHeartbeats 2500000 in
-- The exact root integral reindexes the typed orbital kernel through the original WP law.
open scoped _root_.Classical in
include N Top in
/-- The actual original fixed-type WP expectation keeps one physical
Jacobian, the full original volume product and the precise inverse
carrier-slot factorial. This unnormalized form also retains the
zero-volume cases. -/
theorem actual_typed_carrier_wp_lintegral (hg : WP.Stable g n)
    (beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
      WP.Geometry.HyperbolicCusps.ParabolicCuspClass
        (chosenSourceLift (A.model g n X).surface).group)
    (hLabels : SourceLabelsAgree A hcA beta W₀ hg)
    (h20 : (g, n) ≠ (2, 0))
    (h a k : ℕ) (hs : WP.Stable h (a + k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) (hf₀ : ∀ x, 0 ≤ f x) :
    Measurable (selectedSourceNN A hcA beta h a k f T) ∧
    (∫⁻ X, selectedSourceNN A hcA beta h a k f T X ∂G.wpMeasure g n (fun _ => 0)) =
      (k.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : SlotPattern k,
          ∫⁻ y : PositiveLengths (Fintype.card p.Edge),
            ENNReal.ofReal (huangCarrierFibre G M h a k hs (sourceRootLengths p y).val f T) *
            ENNReal.ofReal (jointKernel P G (skeleton p) {root p}
              (fun _ => h) (fun _ => a) g n y.val) *
            ∏ e, ENNReal.ofReal (y.val e)
            ∂positiveLengthMeasure.restrict (physicalBox _ (2 * T)) := by
  let L := max (⌊2*T/Real.pi⌋₊ + 2) k
  let S := Finset.range (L+1)
  let mu (r : ℕ) := positiveLengthMeasure.restrict (physicalBox r (2 * T))
  let J (r : ℕ) (x : PositiveLengths r) : ℝ≥0∞ := ∏ i, ENNReal.ofReal (x.val i)
  let rootSet (r : ℕ) (o : Top.Orbit g n r) := Finset.univ.filter (fun c =>
    (∀ e : Fin r, ∃ b : Fin 2, (Top.cut o).edgeVertex (e, b) = c) ∧
      carrierTypeMatch (Top.cut o) c h a k)
  let V (r : ℕ) (o : Top.Orbit g n r) (c : Fin (Top.cut o).components) (x : PositiveLengths r) :=
    (Top.cut o).volumeProduct G x.val * rootAverage M (Top.cut o) (Top.cut_stable o) c x f T
  let F (r : ℕ) (o : Top.Orbit g n r) (x : PositiveLengths r) : ℝ≥0∞ :=
    ∑ c ∈ rootSet r o, ENNReal.ofReal (V r o c x)
  let C (r : ℕ) (o : Top.Orbit g n r) := Top.coefficient o
  let Xr (r : ℕ) (o : Top.Orbit g n r) :=
    actualTypedStarShape A hcA beta (Top.cut o) (2 * T) h a k f T
  have hL : ⌊2*T/Real.pi⌋₊ + 2 ≤ L := le_max_left _ _
  have hSource : selectedSourceNN A hcA beta h a k f T =
      (fun X => ∑ r ∈ S, (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : Top.Orbit g n r, Xr r o X) := by
    funext X
    exact original_typed_carrier_eq_finite_shapes A hcA W₀ Top beta hg h a k f T L hL X
  have hOne (r : ℕ) (o : Top.Orbit g n r) :=
    actual_typed_shape_wp_lintegral A hcA W₀ Slices M N (Top.cut o) (2 * T) beta
      (Top.cut_stable o) hg hLabels h20 (Top.cut_connected o) (Top.cut_euler o)
      h a k hk f T B hf hf₀
  have hXr (r : ℕ) : Measurable (fun X => ∑ o : Top.Orbit g n r, Xr r o X) :=
    Finset.measurable_sum _ (fun o _ => (hOne r o).1)
  rw [hSource]
  refine ⟨Finset.measurable_sum _ (fun r _ => measurable_const.mul (hXr r)), ?_⟩
  dsimp only
  rw [lintegral_finsetSum S
    (f := fun r X => (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : Top.Orbit g n r, Xr r o X)
    (fun r _ => measurable_const.mul (hXr r))]
  have hExpand (r : ℕ) :
      (∫⁻ X, (r.factorial : ℝ≥0∞)⁻¹ * ∑ o : Top.Orbit g n r, Xr r o X
        ∂G.wpMeasure g n (fun _ => 0)) =
      (r.factorial : ℝ≥0∞)⁻¹ *
        ∑ o : Top.Orbit g n r, ∫⁻ X, Xr r o X ∂G.wpMeasure g n (fun _ => 0) := by
    rw [lintegral_const_mul _ (hXr r), lintegral_finsetSum _
      (f := fun o : Top.Orbit g n r => Xr r o) (fun o _ => (hOne r o).1)]
  simp_rw [hExpand]
  have hI (r : ℕ) (o : Top.Orbit g n r) :
      (∫⁻ X, Xr r o X ∂G.wpMeasure g n (fun _ => 0)) =
        C r o * ∫⁻ x, F r o x * J r x ∂mu r := (hOne r o).2
  simp_rw [hI]
  have hJ (r : ℕ) : Measurable (J r) := Finset.measurable_prod _
    (fun i _ => ((measurable_pi_apply i).comp measurable_subtype_coe).ennreal_ofReal)
  have hF (r : ℕ) (o : Top.Orbit g n r) : Measurable (fun x => F r o x * J r x) :=
    (Finset.measurable_sum _ (fun c _ =>
      (measurable_root_weight W₀ Slices M N (Top.cut o) (Top.cut_stable o) c f T
        B hf).ennreal_ofReal)).mul (hJ r)
  have hSwap (r : ℕ) : (∑ o : Top.Orbit g n r, C r o * ∫⁻ x, F r o x * J r x ∂mu r) =
      ∫⁻ x, (∑ o : Top.Orbit g n r, C r o * F r o x) * J r x ∂mu r := by
    calc
      _ = ∑ o : Top.Orbit g n r, ∫⁻ x, C r o * (F r o x * J r x) ∂mu r := by
        apply Finset.sum_congr rfl
        intro o _
        exact (lintegral_const_mul _ (hF r o)).symm
      _ = ∫⁻ x, ∑ o : Top.Orbit g n r, C r o * (F r o x * J r x) ∂mu r :=
        (lintegral_finsetSum _ (fun o _ => measurable_const.mul (hF r o))).symm
      _ = _ := by simp only [Finset.sum_mul, mul_assoc]
  simp_rw [hSwap]
  let Z (p : SlotPattern k) := RootCuspAssignments p g h a (n := n)
  let S₀ (p : SlotPattern k) (z : Z p) := (skeleton p).cutData z.val.val.1 z.val.val.2
  let V₀ (r : ℕ) (p : SlotPattern k) (z : Z p) (e : Fin r ≃ Fin (Fintype.card p.Edge))
      (x : PositiveLengths r) :=
    (edgePullback (S₀ p z) e).volumeProduct G x.val *
      rootAverage M (edgePullback (S₀ p z) e)
        (allocated_descriptor_stable p g h z.val e) (root p) x f T
  let V₁ (p : SlotPattern k) (z : Z p) (y : PositiveLengths (Fintype.card p.Edge)) :=
    (S₀ p z).volumeProduct G y.val *
      rootAverage M (S₀ p z) (Finset.mem_filter.mp z.val.property).2 (root p) y f T
  have hENN (r : ℕ) (x : PositiveLengths r) :
      (∑ o : Top.Orbit g n r, C r o * F r o x) =
      (k.factorial : ℝ≥0∞)⁻¹ *
        ∑ p : SlotPattern k, ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
          ENNReal.ofReal (V₀ r p z e x) := by
    have hnonneg (o : Top.Orbit g n r) (c : Fin (Top.cut o).components) : 0 ≤ V r o c x :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (rootAverage_nonnegative M _ _ _ x f T hf₀)
    have hnonneg₀ (p : SlotPattern k) (z : Z p) (e : Fin r ≃ Fin (Fintype.card p.Edge)) :
        0 ≤ V₀ r p z e x :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg)
        (rootAverage_nonnegative M _ _ _ x f T hf₀)
    have hlo (o : Top.Orbit g n r) :
        ENNReal.ofReal (C r o).toReal = C r o := ENNReal.ofReal_toReal (by
      unfold C MulticurveTopology.coefficient
      exact ENNReal.inv_ne_top.mpr
        (by exact_mod_cast (Top.cut o).orientationStabilizerIndex_pos.ne'))
    have hReal := congrArg ENNReal.ofReal
      (actual_typed_carrier_class_sum W₀ Slices M N Top (n := n) (k := k) (r := r)
        g h a hk x f T B hf)
    change ENNReal.ofReal (∑ o : Top.Orbit g n r, (C r o).toReal * ∑ c ∈ rootSet r o, V r o c x) =
      ENNReal.ofReal ((k.factorial : ℝ)⁻¹ *
        ∑ p : SlotPattern k, ∑ z : Z p,
          ∑ e : Fin r ≃ Fin (Fintype.card p.Edge), V₀ r p z e x) at hReal
    rw [ENNReal.ofReal_sum_of_nonneg (fun o _ =>
      mul_nonneg ENNReal.toReal_nonneg (Finset.sum_nonneg fun c _ => hnonneg o c))] at hReal
    conv_lhs at hReal =>
      enter [2,o]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, hlo,
        ENNReal.ofReal_sum_of_nonneg (fun c _ => hnonneg o c)]
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (Nat.cast_nonneg _)),
      ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)),
      ENNReal.ofReal_natCast] at hReal
    conv_rhs at hReal =>
      rw [ENNReal.ofReal_sum_of_nonneg (fun p _ =>
        Finset.sum_nonneg fun z _ => Finset.sum_nonneg fun e _ => hnonneg₀ p z e)]
      enter [2,2,p]
      rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => Finset.sum_nonneg fun e _ => hnonneg₀ p z e)]
      enter [2,z]
      rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => hnonneg₀ p z e)]
    exact hReal
  simp_rw [hENN]
  have hV₀ (r : ℕ) (p : SlotPattern k) (z : Z p) (e : Fin r ≃ Fin (Fintype.card p.Edge)) :
      Measurable (fun x => ENNReal.ofReal (V₀ r p z e x)) :=
    (measurable_root_weight W₀ Slices M N _ (allocated_descriptor_stable p g h z.val e)
      (root p) f T B hf).ennreal_ofReal
  have hLinear (r : ℕ) {ι : Type} [Fintype ι] (f : ι → PositiveLengths r → ℝ≥0∞)
      (hf : ∀ i, Measurable (f i)) :
      (∫⁻ x, (∑ i, f i x) * J r x ∂mu r) = ∑ i, ∫⁻ x, f i x * J r x ∂mu r := by
    simp_rw [Finset.sum_mul]
    exact lintegral_finsetSum _ (fun i _ => (hf i).mul (hJ r))
  let fac := (k.factorial : ℝ≥0∞)⁻¹
  have hReorder (r : ℕ) :
      (∫⁻ x, (fac * ∑ p : SlotPattern k, ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
        ENNReal.ofReal (V₀ r p z e x)) * J r x ∂mu r) =
      fac * ∑ p : SlotPattern k, ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
        ∫⁻ x, ENNReal.ofReal (V₀ r p z e x) * J r x ∂mu r := by
    have hMe (p : SlotPattern k) (z : Z p) :
        Measurable (fun x =>
          ∑ e : Fin r ≃ Fin (Fintype.card p.Edge), ENNReal.ofReal (V₀ r p z e x)) :=
      Finset.measurable_sum _ (fun e _ => hV₀ r p z e)
    have hMp (p : SlotPattern k) :
        Measurable (fun x => ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
          ENNReal.ofReal (V₀ r p z e x)) :=
      Finset.measurable_sum _ (fun z _ => hMe p z)
    have hMixed : Measurable (fun x : PositiveLengths r =>
        (∑ p : SlotPattern k, ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
          ENNReal.ofReal (V₀ r p z e x)) * J r x) :=
      (Finset.measurable_sum _ (fun p _ => hMp p)).mul (hJ r)
    simp_rw [mul_assoc]
    rw [lintegral_const_mul fac hMixed, hLinear r _ hMp]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    rw [hLinear r _ (hMe p)]
    exact Finset.sum_congr rfl (fun z _ => hLinear r _ (hV₀ r p z))
  change (∑ r ∈ S, (r.factorial : ℝ≥0∞)⁻¹ *
    ∫⁻ x, (fac * ∑ p : SlotPattern k, ∑ z : Z p, ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),
      ENNReal.ofReal (V₀ r p z e x)) * J r x ∂mu r) = _
  simp_rw [hReorder]
  let I (r : ℕ) (p : SlotPattern k) (z : Z p) (e : Fin r ≃ Fin (Fintype.card p.Edge)) :=
    ∫⁻ x, ENNReal.ofReal (V₀ r p z e x) * J r x ∂mu r
  let result (p : SlotPattern k) (z : Z p) :=
    ∫⁻ y, ENNReal.ofReal (V₁ p z y) * J _ y ∂mu _
  have hR (p : SlotPattern k) (z : Z p) :
      (∑ r ∈ S, (r.factorial : ℝ≥0∞)⁻¹ * ∑ e, I r p z e) = result p z := by
    have hRank : Fintype.card p.Edge ≤ L := p.edge_count.le.trans
      ((Nat.sub_le _ _).trans (le_max_right _ _))
    simpa only [I, S, V₀, V₁, J, mu, result, ite_eq_left hRank] using
      actual_root_edge_rank_sum W₀ Slices M N (S₀ p z) (Finset.mem_filter.mp z.val.property).2
        (root p) L (2 * T) f T B hf
  change (∑ r ∈ S, (r.factorial : ℝ≥0∞)⁻¹ *
    (fac * ∑ p : SlotPattern k, ∑ z : Z p, ∑ e, I r p z e)) = _
  have hReg : (∑ r ∈ S, (r.factorial : ℝ≥0∞)⁻¹ *
      (fac * ∑ p : SlotPattern k, ∑ z : Z p, ∑ e, I r p z e)) =
      fac * ∑ p : SlotPattern k, ∑ z : Z p, result p z := by
    have inner (r : ℕ) :
        (r.factorial : ℝ≥0∞)⁻¹ * (∑ p : SlotPattern k, ∑ z : Z p, ∑ e, I r p z e) =
          ∑ p : SlotPattern k, ∑ z : Z p, (r.factorial : ℝ≥0∞)⁻¹ * ∑ e, I r p z e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      exact Finset.mul_sum _ _ _
    calc
      _ = ∑ r ∈ S, fac * ∑ p : SlotPattern k, ∑ z : Z p,
          (r.factorial : ℝ≥0∞)⁻¹ * ∑ e, I r p z e := by
        apply Finset.sum_congr rfl
        intro r _
        rw [mul_left_comm, inner]
      _ = fac * ∑ r ∈ S, ∑ p : SlotPattern k, ∑ z : Z p,
          (r.factorial : ℝ≥0∞)⁻¹ * ∑ e, I r p z e :=
        (Finset.mul_sum _ _ _).symm
      _ = _ := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun z _ => hR p z)
  rw [hReg]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  have hVN (z : Z p) : Measurable (fun y => ENNReal.ofReal (V₁ p z y)) :=
    (measurable_root_weight W₀ Slices M N _ (Finset.mem_filter.mp z.val.property).2
      (root p) f T B hf).ennreal_ofReal
  rw [show (∑ z : Z p, result p z) =
    ∫⁻ y, (∑ z : Z p, ENNReal.ofReal (V₁ p z y)) * J _ y ∂mu _
      from (hLinear _ _ hVN).symm]
  apply lintegral_congr_ae
  exact Filter.Eventually.of_forall (fun y => congrArg (fun v => v * J _ y)
    (WP.V5.OrbitalRankless.actual_root_cusp_kernel_sum W₀ Slices M N p g h a hs y f T B hf))

end WP.V5.Spectral.TypedCarrier
