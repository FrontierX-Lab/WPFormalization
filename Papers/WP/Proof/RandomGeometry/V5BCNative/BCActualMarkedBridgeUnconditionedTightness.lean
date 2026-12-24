import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshModulus

/-! Tightness of the original unconditioned traversal paths in their continuous path space. -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring

private abbrev ArityTime := Icc (0 : ℝ) 1
private abbrev ArityPath := C(ArityTime, ℝ)

local instance arityPathMeasurableSpace : MeasurableSpace ArityPath := borel ArityPath
local instance arityPathBorelSpace : BorelSpace ArityPath := ⟨rfl⟩

/-- The initial time of the original traversal interval. -/
def actualMarkedArityTimeZero : ArityTime := ⟨0, by simp⟩

/-- The original traversal path starts at zero. -/
theorem actualMarkedWordArityPath_zero {n : ℕ} (x : Fin n → ℕ × ℕ) :
    actualMarkedWordArityPath x actualMarkedArityTimeZero = 0 := by
  change (Real.sqrt (n : ℝ))⁻¹ *
    (∑ i : Fin n, actualMarkedArityRamp ((n : ℝ) * 0 - (i : ℝ)) *
      (((x i).1 : ℝ) - 1)) = 0
  have hRamp (i : Fin n) : actualMarkedArityRamp (0 - (i : ℝ)) = 0 := by
    have hi : 0 ≤ (i : ℝ) := Nat.cast_nonneg i.val
    unfold actualMarkedArityRamp
    rw [zero_sub, max_eq_left (neg_nonpos.mpr hi)]
    norm_num
  simp only [mul_zero, hRamp, zero_mul, Finset.sum_const_zero]

/-- Mesh-bounded paths anchored at the original initial time. -/
def anchoredArityMeshBounded (L : ℝ) : Set ArityPath :=
  {f | f actualMarkedArityTimeZero = 0 ∧ f ∈ actualMarkedArityMeshBounded L}

private theorem arityMeshAnchored_abs_le {L : ℝ} (hL : 0 ≤ L)
    (f : ArityPath) (hf : f ∈ anchoredArityMeshBounded L) (t : ArityTime) :
    |f t| ≤ 65 * L := by
  have hGap : |(t : ℝ) - (actualMarkedArityTimeZero : ℝ)| ≤ (1 / 32 : ℝ) ^ (0 : ℕ) := by
    change |(t : ℝ) - 0| ≤ _
    simpa only [sub_zero, abs_of_nonneg t.2.1, pow_zero] using t.2.2
  have h := actualMarkedArityMesh_modulus hf.2 hL 0 actualMarkedArityTimeZero t hGap
  simpa only [hf.1, sub_zero, pow_zero, mul_one] using h

private theorem arityMeshAnchored_equicontinuous {L : ℝ} (hL : 0 ≤ L) :
    Equicontinuous (fun (f : anchoredArityMeshBounded L) (t : ArityTime) => f.val t) := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hDecay : Tendsto (fun k : ℕ => 65 * L * (1 / 2 : ℝ)^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
        (by norm_num)).const_mul (65 * L)
  obtain ⟨k, hk⟩ := (hDecay.eventually (gt_mem_nhds hε)).exists
  refine ⟨(1 / 32 : ℝ)^k, by positivity, fun s t hst f => ?_⟩
  change |(s : ℝ) - (t : ℝ)| < (1 / 32 : ℝ)^k at hst
  change |f.val s - f.val t| < ε
  exact (actualMarkedArityMesh_modulus f.property.2 hL k t s hst.le).trans_lt hk

/-- The closure of the original anchored mesh class is compact. -/
theorem isCompact_closure_anchoredArityMeshBounded {L : ℝ} (hL : 0 ≤ L) :
    IsCompact (closure (anchoredArityMeshBounded L)) := by
  let : CompactSpace ArityTime := isCompact_iff_compactSpace.mp isCompact_Icc
  let Kc : Set (Set ArityTime) := {K : Set ArityTime | IsCompact K}
  have hCover : ⋃₀ Kc = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_sUnion.mpr ⟨{t}, isCompact_singleton, mem_singleton _⟩
  let : T2Space (UniformOnFun ArityTime ℝ Kc) := UniformOnFun.t2Space_of_covering hCover
  let F (f : ArityPath) (t : ArityTime) := f t
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := Kc) (fun K hK => hK)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · exact fun _ _ => (arityMeshAnchored_equicontinuous hL).equicontinuousOn _
  · intro K hK t ht
    refine ⟨Icc (-(65 * L)) (65 * L), isCompact_Icc, fun f hf => ?_⟩
    exact abs_le.mp (arityMeshAnchored_abs_le hL f hf t)

/-- The original interpolation law on the continuous, real arity path space. -/
def actualMarkedWordArityPathLaw (n : ℕ) : Measure ArityPath :=
  (actualMarkedWordProbability n).map actualMarkedWordArityPath

/-- The family of original unconditioned traversal interpolation laws
is uniformly tight in continuous path space. -/
theorem actualMarkedWordArityPathLaw_tight :
    IsTightMeasureSet (range actualMarkedWordArityPathLaw) := by
  obtain ⟨C, hC, hTail⟩ := actualMarkedArityMeshBounded_compl_le
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  by_cases hTop : ε = ∞
  · exact ⟨∅, isCompact_empty, fun μ hμ => hTop.symm ▸ le_top⟩
  have hε' : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hTop
  let L := 2 * C / ε.toReal + 1
  have hL₁ : 1 ≤ L :=
    le_add_of_nonneg_left (div_nonneg (mul_nonneg (by norm_num) hC) hε'.le)
  have hL : 0 < L := zero_lt_one.trans_le hL₁
  let K := closure (anchoredArityMeshBounded L)
  have hK : IsCompact K := isCompact_closure_anchoredArityMeshBounded hL.le
  refine ⟨K, hK, ?_⟩
  rintro μ ⟨n, rfl⟩
  unfold actualMarkedWordArityPathLaw
  rw [Measure.map_apply (measurable_actualMarkedWordArityPath n) hK.isClosed.measurableSet.compl]
  have hSub : actualMarkedWordArityPath ⁻¹' Kᶜ ⊆
      {x : Fin n → ℕ × ℕ | actualMarkedWordArityPath x ∉ actualMarkedArityMeshBounded L} := by
    intro x hx hB
    exact hx (subset_closure ⟨actualMarkedWordArityPath_zero x, hB⟩)
  refine (measure_mono hSub).trans ((hTail L hL n).trans ?_)
  rw [← ENNReal.ofReal_toReal hTop]
  apply ENNReal.ofReal_le_ofReal
  have hA : 2 * C ≤ ε.toReal * L := by
    dsimp [L]
    have hId : ε.toReal * (2 * C / ε.toReal) = 2 * C := by field_simp [hε'.ne']
    linarith
  have hPow : L ≤ L^4 := by
    calc
      L = L * 1^3 := by norm_num
      _ ≤ L * L^3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hL₁ 3) hL.le
      _ = L^4 := by ring
  exact (div_le_iff₀ (pow_pos hL _)).2 (hA.trans (mul_le_mul_of_nonneg_left hPow hε'.le))

end WP.V5.Brownian.BC.OrdinaryOffspring
