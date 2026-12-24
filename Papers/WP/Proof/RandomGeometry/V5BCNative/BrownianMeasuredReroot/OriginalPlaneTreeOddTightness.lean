import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeOddIncrements
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeUnconditionedTightness
import Batteries.Tactic.OpenPrivate

/-! Tightness of the original interpolated odd bridge in continuous path space. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal unitInterval

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
open WP.V5.Brownian.BC.OrdinaryOffspring

open private arityMesh_tail_scale from
  Papers.WP.Proof.RandomGeometry.V5BCNative.BCActualMarkedBridgeArityMeshTail

theorem path_mesh_tail (m : ℕ) [MeasurableSpace (OddBridge m)]
    [MeasurableSingletonClass (OddBridge m)] (L : ℝ) (hL : 0 < L) :
    (uniform m).toMeasure {w | w.rootedPath.1 ∉ actualMarkedArityMeshBounded L} ≤
      ENNReal.ofReal (2 * 169 / L ^ 4) := by
  let C : ℝ := 169
  have hC : 0 ≤ C := by norm_num [C]
  let μ := (uniform m).toMeasure
  let A (k : ℕ) (i : Fin (32 ^ k)) : Set (OddBridge m) :=
    {x | L * (1 / 2 : ℝ)^k ≤
      |x.rootedPath.1 (actualMarkedArityMesh k (i.val + 1)) -
        x.rootedPath.1 (actualMarkedArityMesh k i.val)|}
  have hSub :
      {x : OddBridge m | x.rootedPath.1 ∉ actualMarkedArityMeshBounded L} ⊆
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
    have hs : actualMarkedArityMesh k i.val ≤ actualMarkedArityMesh k (i.val + 1) := by
      change (actualMarkedArityMesh k i.val : ℝ) ≤ (actualMarkedArityMesh k (i.val + 1) : ℝ)
      apply sub_nonneg.mp
      rw [actualMarkedArityMesh_step i.isLt]
      positivity
    have hV := path_increment_tail m _ _ hs (L * (1 / 2 : ℝ) ^ k) (by positivity)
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

private local instance pathMeasurable : MeasurableSpace C(I, ℝ) := borel _
private local instance pathBorel : BorelSpace C(I, ℝ) := ⟨rfl⟩

theorem tight_odd_path :
    IsTightMeasureSet
      (range (fun m : ℕ => ((uniform m).map (fun w => w.rootedPath.1)).toMeasure)) := by
  let C : ℝ := 169
  have hC : 0 ≤ C := by norm_num [C]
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
  rintro ν ⟨m, rfl⟩
  let : MeasurableSpace (OddBridge m) := ⊤
  let : MeasurableSingletonClass (OddBridge m) := ⟨fun _ => trivial⟩
  let p (w : OddBridge m) := w.rootedPath.1
  have hp : Measurable p := measurable_of_countable _
  change ((uniform m).map p).toMeasure Kᶜ ≤ ε
  rw [← PMF.toMeasure_map p (uniform m) hp, Measure.map_apply hp hK.isClosed.measurableSet.compl]
  have hSub : p ⁻¹' Kᶜ ⊆
      {w : OddBridge m | w.rootedPath.1 ∉ actualMarkedArityMeshBounded L} := by
    intro w hw hB
    exact hw (subset_closure ⟨actualMarkedWordArityPath_zero w.arityWord, hB⟩)
  refine (measure_mono hSub).trans ((path_mesh_tail m L hL).trans ?_)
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

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.OddBridge
