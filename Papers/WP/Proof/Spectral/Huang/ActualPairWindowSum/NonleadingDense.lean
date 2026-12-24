import Papers.WP.Proof.Spectral.Huang.ActualPairWindowSum.LeadingVolume
import Papers.WP.Proof.Local.TwoRootKernelFold.SignedOrderedExteriorSupport

/-! Vanishing of the exact physical nonleading Huang cut expectation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory Filter
open scoped Classical ENNReal BigOperators _root_.Topology

namespace WP.V5.AHPairWindows
open WP WP.External WP.Critical WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral WP.V5.GenuineChildCut WP.V5.OrbitalVolume
open WP.V5.Stage1 WP.V5.Stage1.JointTopology WP.V5.AHJointKernel
open WP.V5.SourceSlotRealization WP.V5.Stage1.TwoRootSkeleton WP.V5.CutEdgeReindex
open WP.V5.AHJointAllocation WP.V5.Stage1.PairKernelFold

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB)
  (Slices : ClassicalBorderedSlices W0) (M : HuangBorderedModuliFamily.{u,v,w} G)
  (N : NativeBorderedFamilySource Slices M) (Top : MulticurveTopology.{u,v,w,z} G H)

include W0 Slices N in
private theorem normalized_nonleading_stratum_volume_eq_integrals
    (g n : ℕ) (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (α : ℝ≥0∞) :
    α * originalHuangDisjointCutStratumVolume M Top false g n f q T =
      ∑r∈Finset.range (2*(eulerCap (4*T)+2)+1),(r.factorial:ℝ≥0∞)⁻¹*
        ∫⁻x:PositiveLengths r in {x|∀e,x.val e≤2*T},
          (α * (∑o:Top.Orbit g n r,Top.coefficient o*
            ∑roots:Fin 2→Fin (Top.cut o).components,
              if PairCutCover.Eligible (Top.cut o) (eulerCap (4*T)) roots ∧
                  ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1} then
                ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
                  rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T *
                  rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0)) *
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure := by
  unfold originalHuangDisjointCutStratumVolume
  simp only [Bool.false_eq_true,iff_false]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [mul_left_comm α]
  congr 1
  rw [Finset.mul_sum]
  let K (o : Top.Orbit g n r) (x : PositiveLengths r) :=
    ∑roots:Fin 2→Fin (Top.cut o).components,
      if PairCutCover.Eligible (Top.cut o) (eulerCap (4*T)) roots ∧
          ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1} then
        ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
          rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T *
          rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0
  let J (x : PositiveLengths r) := ∏e,ENNReal.ofReal (x.val e)
  let μ := positiveLengthMeasure.restrict (physicalBox r (2*T))
  change (∑o : Top.Orbit g n r, α * (((Top.cut o).orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
      ∫⁻x, K o x * J x ∂μ)) =
    ∫⁻x, (α * ∑o : Top.Orbit g n r, Top.coefficient o * K o x) * J x ∂μ
  have hJ : Measurable J := Finset.measurable_prod _ (fun e _ =>
    ((measurable_pi_apply e).comp measurable_subtype_coe).ennreal_ofReal)
  have hK (o : Top.Orbit g n r) : Measurable (K o) := by
    apply Finset.measurable_sum
    intro roots _
    split_ifs
    · exact measurable_pair_weight W0 Slices M N _ (Top.cut_stable o) (roots 0) (roots 1)
        f q T T B C hf hq
    · exact measurable_const
  have hDist (x : PositiveLengths r) :
      (α * ∑o : Top.Orbit g n r, Top.coefficient o * K o x) * J x =
      ∑o : Top.Orbit g n r,(α * Top.coefficient o) * (K o x * J x) := by
    rw [Finset.mul_sum,Finset.sum_mul]
    simp only [mul_assoc]
  simp_rw [hDist]
  have hM (o : Top.Orbit g n r) : Measurable (fun x : PositiveLengths r =>
      (α * Top.coefficient o) * (K o x * J x)) :=
    measurable_const.mul ((hK o).mul hJ)
  rw [lintegral_finsetSum _ (fun o _ => hM o)]
  apply Finset.sum_congr rfl
  intro o _
  have hInner : Measurable (fun x : PositiveLengths r => K o x * J x) := (hK o).mul hJ
  rw [lintegral_const_mul _ hInner,MulticurveTopology.coefficient,mul_assoc]

/-- A finite physical length and ordering budget for the common two-carrier
stratum. It depends only on the test support radius. -/
noncomputable def nonleadingWindowBudget (T : ℝ) : ℝ :=
  let m := eulerCap (4 * T)
  let W := 2 * T
  let Rng := Finset.range (2 * (m + 2) + 1)
  let Deg := Finset.range (m + 3)
  ∑ r ∈ Rng,
    ((∑ k1 ∈ Deg, ∑ k2 ∈ Deg, ∑ p : SlotPattern (k1 + k2),
        Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge)) : ℕ) : ℝ) *
      W ^ r * (positiveLengthMeasure.restrict (physicalBox r W)).real univ

theorem nonleading_window_budget_nonnegative (T : ℝ) (hT : 0 ≤ T) :
    0 ≤ nonleadingWindowBudget T := by
  unfold nonleadingWindowBudget
  dsimp only
  exact Finset.sum_nonneg (fun _ _ => by positivity)

include W0 Slices N in
/-- The virtual length-box and rank estimates are part of the original
physical integration. A uniform bound for each positive profile suffices. -/
theorem nonleading_stratum_volume_bound_of_patterns
    (g n : ℕ) (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (hg' : 2 * (eulerCap (4 * T) + 2) + 1 ≤ g)
    (α : ℝ≥0∞) (η : ℝ) (hη : 0 ≤ η)
    (hProfiles : ∀ {k1 k2 : Fin (eulerCap (4 * T) + 3)}
      (p : SlotPattern (k1.val + k2.val)) (x : PositiveLengths (Fintype.card p.Edge)),
      x ∈ physicalBox (Fintype.card p.Edge) (2 * T) →
      α * (∑' a : (Fin (Fintype.card (Vertex p) + 1) → ℕ) ×
          (Fin n → Fin (Fintype.card (Vertex p) + 1)),
        nonleadingAdmissibleOrbitalKernel M g (eulerCap (4 * T)) p a (Equiv.refl _) x f q T T) ≤
      ENNReal.ofReal η) :
    α * originalHuangDisjointCutStratumVolume M Top false g n f q T ≤
      ENNReal.ofReal (η * nonleadingWindowBudget T) := by
  let m := eulerCap (4*T)
  let W := 2*T
  have hW : 0 ≤ W := by unfold W; exact mul_nonneg (by norm_num) hf.1
  let Rng := Finset.range (2*(m+2)+1)
  let Deg := Finset.range (m+3)
  let μ (r : ℕ) := positiveLengthMeasure.restrict (physicalBox r W)
  let E (r : ℕ) : ℕ := ∑ k1 ∈ Deg, ∑ k2 ∈ Deg, ∑ p : SlotPattern (k1+k2),
    Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge))
  let D (r : ℕ) : ℝ := (E r : ℝ) * W^r * (μ r).real univ
  let Total := ∑ r ∈ Rng,D r
  have hD (r : ℕ) : 0 ≤ D r := by unfold D; positivity
  let I := Σ a : Fin (m+3), Σ b : Fin (m+3), SlotPattern (a.val+b.val)
  rw [normalized_nonleading_stratum_volume_eq_integrals W0 Slices M N Top
    g n f q T B C hf hq α]
  let K (r k1 k2 : ℕ) (p : SlotPattern (k1+k2)) (x : PositiveLengths r)
      (a : (Fin (Fintype.card (Vertex p)+1) → ℕ) × (Fin n → Fin (Fintype.card (Vertex p)+1)))
      (e : Fin r ≃ Fin (Fintype.card p.Edge)) :=
    nonleadingAdmissibleOrbitalKernel M g m p a e x f q T T
  have hPattern (r k1 k2 : ℕ) (hk1 : k1 ∈ Deg) (hk2 : k2 ∈ Deg)
      (p : SlotPattern (k1+k2)) (x : PositiveLengths r) (hx : x ∈ physicalBox r W) :
      α * (∑'a,∑'e,K r k1 k2 p x a e) ≤
        (Fintype.card (Fin r ≃ Fin (Fintype.card p.Edge)) : ℝ≥0∞) * ENNReal.ofReal η := by
    let i₁ : Fin (m + 3) := ⟨k1, Finset.mem_range.mp hk1⟩
    let i₂ : Fin (m + 3) := ⟨k2, Finset.mem_range.mp hk2⟩
    let pIndex : I := ⟨i₁, i₂, p⟩
    rw [ENNReal.tsum_comm,← ENNReal.tsum_mul_left,tsum_fintype]
    calc
      _ ≤ ∑ e : Fin r ≃ Fin (Fintype.card p.Edge),ENNReal.ofReal η := by
        apply Finset.sum_le_sum
        intro e _
        have hX : positiveLengthEquiv e.symm x ∈ physicalBox (Fintype.card p.Edge) W :=
          fun j => hx (e.symm j)
        have hterm (a) : K r k1 k2 p x a e =
            nonleadingAdmissibleOrbitalKernel M g m p a (Equiv.refl _) (positiveLengthEquiv e.symm x)
              f q T T :=
          nonleading_orbital_physical_reindex W0 Slices M N g m p a e x f q T T B C hf hq
        simp only [hterm]
        exact hProfiles (k1 := i₁) (k2 := i₂) pIndex.2.2 (positiveLengthEquiv e.symm x) hX
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hEach (r : ℕ) :
      (∫⁻x:PositiveLengths r,
          (α * (∑o:Top.Orbit g n r,Top.coefficient o*
            ∑roots:Fin 2→Fin (Top.cut o).components,
              if PairCutCover.Eligible (Top.cut o) m roots ∧
                  ¬ cutAllocationLeading (Top.cut o) {roots 0,roots 1} then
                ENNReal.ofReal ((Top.cut o).volumeProduct G x.val *
                  rootAverage M (Top.cut o) (Top.cut_stable o) (roots 0) x f T *
                  rootAverage M (Top.cut o) (Top.cut_stable o) (roots 1) x q T) else 0)) *
            (∏e,ENNReal.ofReal (x.val e)) ∂μ r) ≤ ENNReal.ofReal (η*D r) := by
    have hmeas : MeasurableSet (physicalBox r W) := by
      simp only [physicalBox,Set.ofPred_forall]
      exact MeasurableSet.iInter (fun e => measurableSet_le
        ((measurable_pi_apply e).comp measurable_subtype_coe) measurable_const)
    let : IsFiniteMeasure (μ r) := isFiniteMeasure_restrict_physicalBox r W
    have hCount (x : PositiveLengths r) (hx : x ∈ physicalBox r W) :
        α * (∑k1∈Deg,∑k2∈Deg,((k1.factorial:ℝ≥0∞)*(k2.factorial:ℝ≥0∞))⁻¹ *
          ∑'p : SlotPattern (k1+k2),∑'a,∑'e,K r k1 k2 p x a e) ≤
          (E r : ℝ≥0∞) * ENNReal.ofReal η := by
      simp only [Finset.mul_sum,tsum_fintype]
      unfold E
      push_cast
      simp only [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro k1 h1
      apply Finset.sum_le_sum
      intro k2 h2
      apply Finset.sum_le_sum
      intro p _
      rw [mul_left_comm α]
      have hFac : ((k1.factorial : ℝ≥0∞)*(k2.factorial : ℝ≥0∞))⁻¹ ≤ 1 := by
        have hk1 : (1:ℝ≥0∞) ≤ k1.factorial := by exact_mod_cast (show 1 ≤ k1.factorial by
          have := Nat.factorial_pos k1
          omega)
        have hk2 : (1:ℝ≥0∞) ≤ k2.factorial := by exact_mod_cast (show 1 ≤ k2.factorial by
          have := Nat.factorial_pos k2
          omega)
        simpa only [inv_one] using (ENNReal.inv_le_inv.mpr (one_le_mul_of_one_le_of_one_le hk1 hk2))
      have hP := hPattern r k1 k2 h1 h2 p x hx
      simp only [tsum_fintype] at hP
      exact (mul_le_mul' hFac hP).trans_eq (one_mul _)
    calc
      _ ≤ ∫⁻_x : PositiveLengths r,ENNReal.ofReal (η*((E r : ℝ)*W^r)) ∂μ r := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := positiveLengthMeasure) hmeas] with x hx
        have hNum := actual_nonleading_orbital_catalogue_weight_le_joint_kernels W0 Slices M N Top
          g n r m (by omega) x f q T T B C hf hq
        have hJac : (∏e,ENNReal.ofReal (x.val e)) ≤ ENNReal.ofReal (W^r) := by
          calc
            _ ≤ ∏_e : Fin r,ENNReal.ofReal W :=
              Finset.prod_le_prod (fun e _ => ENNReal.ofReal_le_ofReal (hx e))
            _ = _ := by rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.ofReal_pow hW]
        calc
          _ ≤ ((E r : ℝ≥0∞) * ENNReal.ofReal η) * ENNReal.ofReal (W^r) :=
            mul_le_mul' ((mul_le_mul' le_rfl hNum).trans (hCount x hx)) hJac
          _ = _ := by
            have hE : (E r : ℝ≥0∞) = ENNReal.ofReal (E r : ℝ) := by simp
            rw [hE, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
      _ = _ := by
        rw [lintegral_const,← ENNReal.ofReal_toReal (measure_ne_top (μ r) univ),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        unfold D Measure.real
        ring
  change (∑ r ∈ Rng,(r.factorial:ℝ≥0∞)⁻¹ * _) ≤ ENNReal.ofReal (η * Total)
  have hfBound (r : ℕ) : (r.factorial : ℝ≥0∞)⁻¹ ≤ 1 := by
    have hr : (1:ℝ≥0∞) ≤ r.factorial := by exact_mod_cast (show 1 ≤ r.factorial by
      have := Nat.factorial_pos r
      omega)
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr hr
  calc
    _ ≤ ∑ r ∈ Rng,ENNReal.ofReal (η*D r) := by
      apply Finset.sum_le_sum
      intro r _
      exact (mul_le_mul' (hfBound r) (hEach r)).trans_eq (one_mul _)
    _ = ENNReal.ofReal (η*Total) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun r _ => mul_nonneg hη (hD r))]
      congr 1
      unfold Total
      rw [Finset.mul_sum]

include W0 Slices N in
/-- All physical nonleading Huang types are negligible after the original
probability and n-squared normalization. There is a single fixed finite
budget for the true ordered root degrees and edge patterns. -/
theorem original_nonleading_huang_cut_volume_dense_small
    (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ)/(gs i : ℝ)) atTop atTop)
    (f q : ℝ → ℝ) (T B C : ℝ) (hf : HuangTest f T B) (hq : HuangTest q T C)
    (hfn : ∀ x, 0 ≤ f x) (hqn : ∀ x, 0 ≤ q x) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      ENNReal.ofReal (((cuspVolume G (gs i) (ns i))⁻¹) / (ns i : ℝ)^2) *
        originalHuangDisjointCutStratumVolume M Top false (gs i) (ns i) f q T ≤ ENNReal.ofReal ε := by
  intro ε hε
  let m := eulerCap (4 * T)
  let W := 2 * T
  have hW : 0 ≤ W := by unfold W; exact mul_nonneg (by norm_num) hf.1
  let V := nonleadingWindowBudget T
  have hV : 0 ≤ V := nonleading_window_budget_nonnegative T hf.1
  let η := ε / (V + 1)
  have hη : 0 < η := div_pos hε (by linarith)
  let I := Σ a : Fin (m + 3), Σ b : Fin (m + 3), SlotPattern (a.val + b.val)
  have hAll (t : I) := actual_nonleading_orbital_pattern_dense_bound W0 Slices M N m t.2.2
    gs ns hg hd f q T T B C W hW hf hq hfn hqn η hη
  have hLate := (eventually_all_finite (I := (univ : Set I)) Set.finite_univ).mpr
    (fun t _ => hAll t)
  filter_upwards [hLate, hg.eventually_ge_atTop (2 * (m + 2) + 1)] with i hi hg'
  let α := ENNReal.ofReal (((cuspVolume G (gs i) (ns i))⁻¹) / (ns i : ℝ) ^ 2)
  have hBound := nonleading_stratum_volume_bound_of_patterns W0 Slices M N Top
    (gs i) (ns i) f q T B C hf hq hg' α η hη.le (fun {k1 k2} p x hx =>
      hi (⟨k1, k2, p⟩ : I) (mem_univ _) x hx)
  apply hBound.trans
  apply ENNReal.ofReal_le_ofReal
  change ε / (V + 1) * V ≤ ε
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ (by linarith : 0 < V + 1)).mpr (by nlinarith)

end WP.V5.AHPairWindows
