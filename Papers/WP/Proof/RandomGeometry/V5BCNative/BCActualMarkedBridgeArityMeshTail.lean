import Mathlib.Analysis.SpecificLimits.Basic
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgePathIncrementMoment

/-! Uniform adjacent-mesh control of the original arity paths. -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring

/-- A point of the base-32 mesh on the actual unit traversal interval. -/
def actualMarkedArityMesh (k i : ℕ) : Icc (0 : ℝ) 1 :=
  ⟨min 1 ((i : ℝ) / (32 : ℝ)^k), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩

/-- On the actual mesh there is no clipping between the endpoints. -/
theorem actualMarkedArityMesh_coe {k i : ℕ} (hi : i ≤ 32 ^ k) :
    (actualMarkedArityMesh k i : ℝ) = (i : ℝ) / (32 : ℝ)^k := by
  have hPos : 0 < (32 : ℝ)^k := by positivity
  have hLe : (i : ℝ) ≤ (32 : ℝ)^k := by exact_mod_cast hi
  change min 1 ((i : ℝ) / (32 : ℝ)^k) = _
  exact min_eq_right ((div_le_iff₀ hPos).2 (by simpa only [one_mul] using hLe))

/-- Two adjacent original mesh points have the exact mesh spacing. -/
theorem actualMarkedArityMesh_step {k i : ℕ} (hi : i < 32 ^ k) :
    (actualMarkedArityMesh k (i + 1) : ℝ) - (actualMarkedArityMesh k i : ℝ) =
      ((32 : ℝ)^k)⁻¹ := by
  rw [actualMarkedArityMesh_coe (Nat.succ_le_of_lt hi), actualMarkedArityMesh_coe hi.le,
    Nat.cast_succ]
  ring

/-- Paths whose adjacent increments at every base-32 scale are
bounded by a fixed decreasing geometric sequence. -/
def actualMarkedArityMeshBounded (L : ℝ) :
    Set C(Icc (0 : ℝ) 1, ℝ) :=
  {f | ∀ k i : ℕ, i < 32^k →
    |f (actualMarkedArityMesh k (i + 1)) - f (actualMarkedArityMesh k i)| ≤ L * (1 / 2 : ℝ)^k}

private theorem arityMesh_tail_scale (C L : ℝ) (hL : 0 < L) (k : ℕ) :
    (32 : ℝ)^k * (C * (((32 : ℝ)^k)⁻¹)^2 / (L * (1 / 2 : ℝ)^k)^4) =
      (C / L^4) * (1 / 2 : ℝ)^k := by
  have hBig : (((32 : ℝ)^k)⁻¹)^2 = (1 / 1024 : ℝ)^k := by
    rw [← inv_pow, ← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hSmall : (L * (1 / 2 : ℝ)^k)^4 = L^4 * (1 / 16 : ℝ)^k := by
    rw [mul_pow, ← pow_mul (1 / 2 : ℝ), Nat.mul_comm k 4, pow_mul]
    norm_num
  rw [hBig, hSmall]
  calc
    _ = (C / L^4) * ((32 : ℝ)^k * ((1 / 1024 : ℝ)^k / (1 / 16 : ℝ)^k)) := by
      have hPower : (1 / 16 : ℝ)^k ≠ 0 := by positivity
      field_simp [hL.ne', hPower]
    _ = _ := by
      rw [← div_pow, ← mul_pow]
      norm_num

/-- The true unconditioned word laws have a uniform summable bound for
failure of the adjacent-mesh control. -/
theorem actualMarkedArityMeshBounded_compl_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 0 < L → ∀ n : ℕ,
      actualMarkedWordProbability n
        {x | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L} ≤
        ENNReal.ofReal (2 * C / L^4) := by
  obtain ⟨C, hC, hTail⟩ := actualMarkedArityPath_increment_tail
  refine ⟨C, hC, fun L hL n => ?_⟩
  let μ := actualMarkedWordProbability n
  let : IsProbabilityMeasure actualBCMarkedOffspring := actualBCMarkedOffspring_probability
  let A (k : ℕ) (i : Fin (32 ^ k)) : Set (Fin n → ℕ × ℕ) :=
    {x | L * (1 / 2 : ℝ)^k ≤
      |actualMarkedWordArityPath x (actualMarkedArityMesh k (i.val + 1)) -
        actualMarkedWordArityPath x (actualMarkedArityMesh k i.val)|}
  have hSub :
      {x : Fin n → ℕ × ℕ | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L} ⊆
        ⋃ k, ⋃ i, A k i := by
    intro x hx
    by_contra h
    apply hx
    intro k i hi
    have hI : x ∉ A k ⟨i, hi⟩ := fun hm => h
      (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨i, hi⟩, hm⟩⟩)
    exact (lt_of_not_ge hI).le
  let D (k : ℕ) := C * (((32 : ℝ)^k)⁻¹)^2 / (L * (1 / 2 : ℝ)^k)^4
  have hD (k : ℕ) : 0 ≤ D k := by unfold D; positivity
  have hEdge (k : ℕ) (i : Fin (32 ^ k)) : μ (A k i) ≤ ENNReal.ofReal (D k) := by
    have hV := hTail n (actualMarkedArityMesh k i.val) (actualMarkedArityMesh k (i.val + 1))
      (L * (1 / 2 : ℝ)^k) (by positivity)
    rw [actualMarkedArityMesh_step i.isLt] at hV
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (hD k)).2 hV
  have hScale (k : ℕ) : μ (⋃ i, A k i) ≤ ENNReal.ofReal ((C / L^4) * (1 / 2 : ℝ)^k) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hEdge k)).trans_eq ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat, arityMesh_tail_scale C L hL k]
  have hGeom : Summable (fun k : ℕ => (1 / 2 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  calc
    μ _ ≤ μ (⋃ k, ⋃ i, A k i) := measure_mono hSub
    _ ≤ ∑' k : ℕ, μ (⋃ i, A k i) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((C / L^4) * (1 / 2 : ℝ)^k) := ENNReal.tsum_le_tsum hScale
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hGeom.mul_left (C / L^4)),
        hGeom.tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      congr 1
      ring

end WP.V5.Brownian.BC.OrdinaryOffspring
