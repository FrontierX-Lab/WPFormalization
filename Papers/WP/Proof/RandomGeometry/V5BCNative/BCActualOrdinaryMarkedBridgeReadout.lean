import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUncenteredCycleLimit
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualOrdinaryMarkedCycleMass

/-! The original ordinary tree readout uses the same jointly conditioned first-passage law. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology BoundedContinuousFunction

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev Word (n : ℕ) := Fin n → ℕ × ℕ
private abbrev ArityPath := C(Icc (0 : ℝ) 1, ℝ)

/-- The old periodic walk readout and the new finite prefix sums read precisely the same
original offspring increments throughout one traversal. -/
theorem actualMarkedBridgeIntegerArityPartialSum_eq_walk {n m : ℕ} [NeZero n]
    (x : Word n) (hm : m ≤ n) :
    actualMarkedBridgeIntegerArityPartialSum x m =
      bridgeWordWalk (ordinaryMarkedIncrement x) m := by
  let f (i : ℕ) := ordinaryMarkedIncrement x (Fin.ofNat n i)
  have hEq (i : Fin n) : f i.val = (actualBCMarkedOffspringStep (x i)).1 := by
    have hi : Fin.ofNat n i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [show f i.val = ordinaryMarkedIncrement x (Fin.ofNat n i.val) from rfl, hi]
    rfl
  unfold actualMarkedBridgeIntegerArityPartialSum
  simp_rw [← hEq]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < m then f i else 0) n]
  change _ = ∑ i ∈ Finset.range m, f i
  symm
  calc
    _ = ∑ i ∈ Finset.range m, if i < m then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_left (Finset.mem_range.mp hi)]
    _ = _ := Finset.sum_subset (Finset.range_mono hm) (by
      intro i _ hi
      rw [ite_eq_right (fun h => hi (Finset.mem_range.mpr h))])

private theorem sum_fst_eq_walk {n : ℕ} [NeZero n] (x : Word n) :
    (actualMarkedWordSum x).1 = bridgeWordWalk (ordinaryMarkedIncrement x) n := by
  rw [bridgeWordWalk_length]
  simp only [actualMarkedWordSum, Prod.fst_sum]
  rfl

private theorem sum_snd_eq_leaves {n : ℕ} (x : Word n) :
    (actualMarkedWordSum x).2 = ((∑ i, (x i).2 : ℕ) : ℤ) := by
  simp only [actualMarkedWordSum, Prod.snd_sum, Nat.cast_sum]
  rfl

/-- The actual marked first-passage event from the cyclic bridge is the original ordinary
tree word event with the same number of red leaves. -/
theorem actualMarkedBridgeFirstPassage_eq_ordinary {n : ℕ} [NeZero n] (leaves : ℕ) :
    actualMarkedBridgeFirstPassage (n := n) (-1, leaves) = ordinaryMarkedFirstPassage n leaves := by
  ext x
  change (actualMarkedWordSum x = (-1, (leaves : ℤ)) ∧
      ∀ j : Fin n, 0 ≤ actualMarkedBridgeIntegerArityPartialSum x j.val) ↔
    ((bridgeWordWalk (ordinaryMarkedIncrement x) n = -1 ∧
      ∀ j : Fin n, 0 ≤ bridgeWordWalk (ordinaryMarkedIncrement x) j.val) ∧
      ∑ i, (x i).2 = leaves)
  simp only [Prod.ext_iff, sum_fst_eq_walk, sum_snd_eq_leaves, Int.natCast_inj]
  simp_rw [actualMarkedBridgeIntegerArityPartialSum_eq_walk x (Fin.isLt _).le]
  tauto

/-- The selected good rotation, read as a list, has the original ordinary marked tree word law
at the same length and red-leaf count, with the exact cyclic normalization. -/
theorem actualMarkedBridgeGoodWord_list_eq_ordinary {n : ℕ} [NeZero n] (leaves : ℕ) :
    (actualMarkedBridgeConditioned n (-1, leaves)).map
      (List.ofFn ∘ actualMarkedBridgeSelectGoodWord (NeZero.pos n)) =
      (((actualMarkedWordProbability n) {x | actualMarkedWordSum x = (-1, (leaves : ℤ))})⁻¹ * n) •
        originalOrdinaryMarkedWordLaw.restrict
          {w | w.length = n ∧ (w.map Prod.snd).sum = leaves} := by
  rw [← Measure.map_map (measurable_of_countable List.ofFn)
    (measurable_of_countable (actualMarkedBridgeSelectGoodWord (NeZero.pos n))),
    actualMarkedBridgeConditioned_map_goodWord (NeZero.pos n) (-1, (leaves : ℤ)) rfl,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    actualMarkedBridgeFirstPassage_eq_ordinary leaves,
    originalOrdinaryMarkedWordLaw_restrict_length_leaves (n := n) leaves]

/-- Convert a marked list of the prescribed original length into its actual linear arity path. -/
def originalOrdinaryMarkedListArity (n : ℕ) (w : List (ℕ × ℕ)) : ArityPath :=
  actualMarkedWordArityPath (fun i : Fin n => (w[i.val]?).getD (0, 0))

theorem originalOrdinaryMarkedListArity_ofFn {n : ℕ} (x : Word n) :
    originalOrdinaryMarkedListArity n (List.ofFn x) = actualMarkedWordArityPath x := by
  unfold originalOrdinaryMarkedListArity
  congr 1
  funext i
  simp [i.isLt]

/-- The original uncentered interpolation probability, at an admissible exact endpoint,
is the normalized readout of the original ordinary marked tree word law. -/
theorem actualMarkedBridgeCycleArityProbability_eq_ordinary (p : ProbabilityMeasure ArityPath)
    {n : ℕ} [NeZero n] (leaves : ℕ)
    (hPos : 0 < actualMarkedBridgePointMass n (-1, (leaves : ℤ))) :
    (actualMarkedBridgeCycleArityProbability p n (-1, leaves) : Measure ArityPath) =
      (((actualMarkedWordProbability n) {x | actualMarkedWordSum x = (-1, (leaves : ℤ))})⁻¹ * n) •
        (originalOrdinaryMarkedWordLaw.restrict
          {w | w.length = n ∧ (w.map Prod.snd).sum = leaves}).map
            (originalOrdinaryMarkedListArity n) := by
  have hL := congrArg (Measure.map (originalOrdinaryMarkedListArity n))
    (actualMarkedBridgeGoodWord_list_eq_ordinary (n := n) leaves)
  rw [Measure.map_map (measurable_of_countable _)
    (measurable_of_countable _),
    Measure.map_smul _ (measurable_of_countable _).aemeasurable] at hL
  rw [actualMarkedBridgeCycleArityProbability_toMeasure p (NeZero.pos n) _ hPos rfl, ← hL]
  congr 1
  funext x
  exact (originalOrdinaryMarkedListArity_ofFn
    (actualMarkedBridgeSelectGoodWord (NeZero.pos n) x)).symm

/-- For original ordinary tree words of a given length and red-leaf count, the normalized
original arity readout converges to the minimum-shifted actual centered Wiener bridge. -/
theorem originalOrdinaryMarkedListArity_integral_limit
    (leaves : ℕ → ℕ) (d : ℝ)
    (hz : Tendsto (fun n => actualMarkedBridgeScaledEndpoint n (-1, (leaves n : ℤ))) atTop
      (𝓝 (0, d)))
    (f : ArityPath →ᵇ ℝ) :
    Tendsto (fun n =>
      ((((actualMarkedWordProbability n) {x | actualMarkedWordSum x =
        (-1, (leaves n : ℤ))})⁻¹ * n : ℝ≥0∞).toReal) *
        ∫ w, f (originalOrdinaryMarkedListArity n w) ∂originalOrdinaryMarkedWordLaw.restrict
          {w | w.length = n ∧ (w.map Prod.snd).sum = leaves n})
      atTop (𝓝 (∫ x, f x ∂((((actualMarkedBridgeWienerLaw 0).map
        actualArityBridgeAttachMinimum).map (Function.uncurry actualArityBridgeCircularRotation) :
          ProbabilityMeasure ArityPath) : Measure ArityPath))) := by
  let z (n : ℕ) : ℤ × ℤ := (-1, leaves n)
  let p := actualMarkedBridgeWienerLaw 0
  let K := insert (0, d) (range fun n => actualMarkedBridgeScaledEndpoint n (z n))
  obtain ⟨c, hc, hPos⟩ := actualMarkedBridge_pointMass_uniform_lower_on
    hz.isCompact_insert_range (show K.Nonempty from ⟨(0, d), mem_insert _ _⟩)
  have hW := actualMarkedBridgeCycleArityProbability_weak_limit p z d
    (Eventually.of_forall fun _ => rfl) hz
  have hF := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℝ).1 hW f
  apply hF.congr'
  filter_upwards [hPos, eventually_gt_atTop (0 : ℕ)] with n hN hn
  let : NeZero n := ⟨hn.ne'⟩
  have hL : 0 < actualMarkedBridgePointMass n (z n) :=
    pos_of_mul_pos_right (hc.trans_le (hN (z n) (mem_insert_of_mem _ (mem_range_self n))))
      (Nat.cast_nonneg n)
  have hμ := actualMarkedBridgeCycleArityProbability_eq_ordinary p (leaves n) hL
  change (∫ x, f x
    ∂(actualMarkedBridgeCycleArityProbability p n (z n) : Measure ArityPath)) = _
  rw [hμ, integral_smul_measure,
    integral_map (measurable_of_countable _).aemeasurable
      f.continuous.measurable.aestronglyMeasurable, smul_eq_mul]

end WP.V5.Brownian.BC.OrdinaryOffspring
