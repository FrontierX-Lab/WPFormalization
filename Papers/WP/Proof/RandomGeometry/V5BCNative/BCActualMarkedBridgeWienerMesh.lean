import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeGaussianArityReadout

/-! The finite physical time mesh with the terminal block of the original arity bridge. -/

noncomputable section

set_option autoImplicit false

open Set MeasureTheory ProbabilityTheory WP.Probability.Wiener
open scoped NNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W : Measure WienerPath := standardWienerPathLaw.toMeasure
private abbrev A := actualBCMarkedProjectionVariance (1, 0)

private def prefixSet {n : ℕ} (j : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.val < j.val

private theorem prefixSet_succ {n : ℕ} (j : Fin n) :
    prefixSet j.succ = insert j (prefixSet j.castSucc) := by
  ext i
  simp only [prefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.val_succ, Fin.val_castSucc]
  constructor
  · intro h
    by_cases he : i = j
    · exact Or.inl he
    · exact Or.inr (by have hne : i.val ≠ j.val := fun h => he (Fin.ext h); omega)
  · rintro (rfl | h)
    · omega
    · omega

private theorem prefixSet_not_mem {n : ℕ} (j : Fin n) :
    j ∉ prefixSet j.castSucc := by simp [prefixSet]

/-- The time mesh corresponding to a finite sequence of nonnegative interval lengths. -/
def actualMarkedBridgeTimeMesh {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (j : Fin (n + 1)) : ℝ≥0 :=
  ⟨∑ i ∈ prefixSet j, b i, Finset.sum_nonneg (fun i _ => hb i)⟩

/-- The mesh increments are precisely the prescribed physical lengths. -/
theorem actualMarkedBridgeTimeMesh_sub {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j)
    (j : Fin n) :
    (actualMarkedBridgeTimeMesh b hb j.succ : ℝ) -
      (actualMarkedBridgeTimeMesh b hb j.castSucc : ℝ) = b j := by
  change (∑ i ∈ prefixSet j.succ, b i) - (∑ i ∈ prefixSet j.castSucc, b i) = _
  rw [prefixSet_succ, Finset.sum_insert (prefixSet_not_mem j), add_sub_cancel_right]

theorem actualMarkedBridgeTimeMesh_zero {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) :
    actualMarkedBridgeTimeMesh b hb 0 = 0 := by
  apply NNReal.coe_injective
  change (∑ i ∈ prefixSet (0 : Fin (n + 1)), b i) = 0
  simp [prefixSet]

theorem actualMarkedBridgeTimeMesh_last {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 ≤ b j) :
    (actualMarkedBridgeTimeMesh b hb (Fin.last n) : ℝ) = ∑ i, b i := by
  change (∑ i ∈ prefixSet (Fin.last n), b i) = _
  have h : prefixSet (Fin.last n) = Finset.univ := by
    ext i
    simp [prefixSet]
  rw [h]

theorem actualMarkedBridgeTimeMesh_strictMono {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 < b j) :
    StrictMono (actualMarkedBridgeTimeMesh b (fun j => (hb j).le)) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  change (actualMarkedBridgeTimeMesh b (fun j => (hb j).le) j.castSucc : ℝ) <
    (actualMarkedBridgeTimeMesh b (fun j => (hb j).le) j.succ : ℝ)
  exact sub_pos.mp ((actualMarkedBridgeTimeMesh_sub b _ j).symm ▸ hb j)

private theorem prefix_sum_telescope {n : ℕ} (b : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    (∑ i ∈ prefixSet j, (b i.succ - b i.castSucc)) = b j - b 0 := by
  induction j using Fin.induction with
  | zero => simp [prefixSet]
  | succ j ih =>
    rw [prefixSet_succ, Finset.sum_insert (prefixSet_not_mem j), ih]
    ring

/-- The weighted increments telescope to the Wiener position at the original mesh time. -/
theorem actualMarkedBridgeWienerMesh_prefix {n : ℕ} (b : Fin n → ℝ) (hb : ∀ j, 0 < b j)
    (B : WienerPath) (j : Fin (n + 1)) :
    let t := actualMarkedBridgeTimeMesh b (fun j => (hb j).le)
    (∑ i ∈ prefixSet j, Real.sqrt (b i) *
      actualMarkedBridgeNormalizedWienerIncrement t i B) =
      Real.sqrt A * (B (t j) - B 0) := by
  intro t
  have h (i : Fin n) : Real.sqrt (b i) * actualMarkedBridgeNormalizedWienerIncrement t i B =
      Real.sqrt A * (B (t i.succ) - B (t i.castSucc)) := by
    unfold actualMarkedBridgeNormalizedWienerIncrement
    rw [show (t i.succ : ℝ) - (t i.castSucc : ℝ) = b i from
      actualMarkedBridgeTimeMesh_sub b _ i]
    field_simp [(Real.sqrt_pos.2 (hb i)).ne']
  simp_rw [h]
  rw [← Finset.mul_sum, prefix_sum_telescope (fun i => B (t i)),
    show t 0 = 0 from actualMarkedBridgeTimeMesh_zero b _]


/-- All physical intervals of the original marked partition, including its remaining terminal. -/
def actualMarkedBridgeProportionalAllLengths {r : ℕ} (a : Fin r → ℝ) : Fin (r + 1) → ℝ :=
  Fin.snoc a (1 - ∑ j, a j)

theorem actualMarkedBridgeProportionalAllLengths_pos {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 < a j) (hA : ∑ j, a j < 1) (j : Fin (r + 1)) :
    0 < actualMarkedBridgeProportionalAllLengths a j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa [actualMarkedBridgeProportionalAllLengths] using sub_pos.mpr hA
  · simpa [actualMarkedBridgeProportionalAllLengths] using ha i

private theorem prefixSet_cast_prefix {r : ℕ} (j : Fin r) :
    prefixSet j.castSucc.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
  ext i
  refine Fin.lastCases ?_ (fun b => ?_) i
  · simp [prefixSet, Fin.lt_def]
  · simp [prefixSet, Finset.mem_Iio]

private theorem total_prefixSet {n : ℕ} : prefixSet (Fin.last n) = Finset.univ := by
  ext i
  simp [prefixSet]

/-- A proportional Wiener mesh reads the exact unit Brownian bridge at every original chosen
interior time after the normalized arity increments are recombined. -/
theorem actualMarkedBridgeProportionalWiener_readout {r : ℕ} (a : Fin r → ℝ)
    (ha : ∀ j, 0 < a j) (hA : ∑ j, a j < 1) (e : ℝ) (B : WienerPath) (h0 : B 0 = 0) :
    let b := actualMarkedBridgeProportionalAllLengths a
    let t := actualMarkedBridgeTimeMesh b
      (fun j => (actualMarkedBridgeProportionalAllLengths_pos a ha hA j).le)
    actualMarkedBridgeScalarGaussianReadout a e
      (fun j => actualMarkedBridgeNormalizedWienerIncrement t j B) =
      actualMarkedBridgeArityEvaluation
        (actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le)
        (actualMarkedBridgeWiener e B) := by
  intro b t
  let X (j : Fin (r + 1)) := actualMarkedBridgeNormalizedWienerIncrement t j B
  have hb (j : Fin (r + 1)) : 0 < b j := actualMarkedBridgeProportionalAllLengths_pos a ha hA j
  have hSum : ∑ j, b j = 1 := by
    rw [Fin.sum_univ_castSucc]
    simp [b, actualMarkedBridgeProportionalAllLengths]
  have hLast : t (Fin.last (r + 1)) = 1 := by
    apply NNReal.coe_injective
    rw [actualMarkedBridgeTimeMesh_last b, hSum]
    rfl
  have hTot : (∑ j, Real.sqrt (a j) * X j.castSucc) +
      Real.sqrt (1 - ∑ j, a j) * X (Fin.last r) = Real.sqrt A * B 1 := by
    have h := actualMarkedBridgeWienerMesh_prefix b hb B (Fin.last (r + 1))
    change (∑ i ∈ prefixSet (Fin.last (r + 1)), Real.sqrt (b i) * X i) =
      Real.sqrt A * (B (t (Fin.last (r + 1))) - B 0) at h
    rw [total_prefixSet, Fin.sum_univ_castSucc] at h
    simpa [b, actualMarkedBridgeProportionalAllLengths, X, hLast, h0] using h
  apply PiLp.ext
  intro j
  let u := actualMarkedBridgeProportionalTime a (fun j => (ha j).le) hA.le j
  have hTime : t j.castSucc.castSucc = (u : ℝ).toNNReal := by
    apply NNReal.coe_injective
    rw [Real.coe_toNNReal _ u.2.1]
    change (∑ b' ∈ prefixSet j.castSucc.castSucc, b b') = ∑ c ∈ Finset.Iio j, a c
    rw [prefixSet_cast_prefix, Finset.sum_map]
    simp [b, actualMarkedBridgeProportionalAllLengths]
  have hP : (∑ i ∈ Finset.Iio j, Real.sqrt (a i) * X i.castSucc) =
      Real.sqrt A * B ((u : ℝ).toNNReal) := by
    have h := actualMarkedBridgeWienerMesh_prefix b hb B j.castSucc.castSucc
    change (∑ i ∈ prefixSet j.castSucc.castSucc, Real.sqrt (b i) * X i) =
      Real.sqrt A * (B (t j.castSucc.castSucc) - B 0) at h
    rw [prefixSet_cast_prefix, Finset.sum_map] at h
    simpa [b, actualMarkedBridgeProportionalAllLengths, X, hTime, h0] using h
  change (∑ i ∈ Finset.Iio j, Real.sqrt (a i) * X i.castSucc) -
      (u : ℝ) * ((∑ i, Real.sqrt (a i) * X i.castSucc) +
        Real.sqrt (1 - ∑ i, a i) * X (Fin.last r)) + (u : ℝ) * e =
      actualMarkedBridgeWiener e B u
  rw [hP, hTot]
  change _ = Real.sqrt A * (B ((u : ℝ).toNNReal) - (u : ℝ) * B 1) + (u : ℝ) * e
  ring

end WP.V5.Brownian.BC.OrdinaryOffspring
