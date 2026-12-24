import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.UniformSpace.Ascoli
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinaryGeometricMeshModulus
import Papers.WP.Proof.RandomGeometry.V5BCNative.BCOrdinarySpatialMeshExponents

/-! At the spatial scaling, a twenty-fourth increment moment with a geometric mesh tail
gives summable control on the existing base-32 contour meshes. -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC

open OrdinaryOffspring

private abbrev MeshTime := Icc (0 : ℝ) 1
private abbrev MeshPath := C(MeshTime, ℝ)

/-- Mesh-bounded paths anchored at the original initial time. -/
private def anchoredSpatialMeshBounded (ρ L : ℝ) : Set MeshPath :=
  {f | f spatialMeshTimeZero = 0 ∧ f ∈ spatialGeometricMeshBounded ρ L}

private theorem spatialMeshAnchored_abs_le {ρ L : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (f : MeshPath) (hf : f ∈ anchoredSpatialMeshBounded ρ L) (t : MeshTime) :
    |f t| ≤ (2 * (32 * L * ρ / (1 - ρ)) + L) := by
  have hGap : |(t : ℝ) - (spatialMeshTimeZero : ℝ)| ≤ (1 / 32 : ℝ) ^ (0 : ℕ) := by
    change |(t : ℝ) - 0| ≤ _
    simpa only [sub_zero, abs_of_nonneg t.2.1, pow_zero] using t.2.2
  have h := spatialGeometricMesh_modulus hf.2 hL hρ hρ₁ 0 spatialMeshTimeZero t hGap
  simpa only [hf.1, sub_zero, pow_zero, mul_one] using h

private theorem spatialMeshAnchored_equicontinuous {ρ L : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Equicontinuous (fun (f : anchoredSpatialMeshBounded ρ L) (t : MeshTime) => f.val t) := by
  apply UniformEquicontinuous.equicontinuous
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  have hDecay : Tendsto (fun k : ℕ => (2 * (32 * L * ρ / (1 - ρ)) + L) * ρ^k) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).const_mul (2 * (32 * L * ρ / (1 - ρ)) + L)
  obtain ⟨k, hk⟩ := (hDecay.eventually (gt_mem_nhds hε)).exists
  refine ⟨(1 / 32 : ℝ)^k, by positivity, fun s t hst f => ?_⟩
  change |(s : ℝ) - (t : ℝ)| < (1 / 32 : ℝ)^k at hst
  change |f.val s - f.val t| < ε
  exact (spatialGeometricMesh_modulus f.property.2 hL hρ hρ₁ k t s hst.le).trans_lt hk

/-- The closure of the original anchored mesh class is compact. -/
private theorem isCompact_closure_anchoredSpatialMeshBounded {ρ L : ℝ} (hL : 0 ≤ L) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    IsCompact (closure (anchoredSpatialMeshBounded ρ L)) := by
  let : CompactSpace MeshTime := isCompact_iff_compactSpace.mp isCompact_Icc
  let Kc : Set (Set MeshTime) := {K : Set MeshTime | IsCompact K}
  have hCover : ⋃₀ Kc = univ := by
    apply eq_univ_of_forall
    intro t
    exact mem_sUnion.mpr ⟨{t}, isCompact_singleton, mem_singleton _⟩
  let : T2Space (UniformOnFun MeshTime ℝ Kc) := UniformOnFun.t2Space_of_covering hCover
  let F (f : MeshPath) (t : MeshTime) := f t
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (F := F)
    (𝔖 := Kc) (fun K hK => hK)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · exact fun _ _ => (spatialMeshAnchored_equicontinuous hL hρ hρ₁).equicontinuousOn _
  · intro K hK t ht
    refine ⟨Icc (-((2 * (32 * L * ρ / (1 - ρ)) + L))) ((2 * (32 * L * ρ / (1 - ρ)) + L)), isCompact_Icc, fun f hf => ?_⟩
    exact abs_le.mp (spatialMeshAnchored_abs_le hL hρ hρ₁ f hf t)

private theorem measure_closure_anchoredMesh_compl_le (μ : Measure MeshPath) (ρ L : ℝ)
    (hZero : ∀ᵐ f ∂μ, f spatialMeshTimeZero = 0) :
    μ (closure (anchoredSpatialMeshBounded ρ L))ᶜ ≤ μ (spatialGeometricMeshBounded ρ L)ᶜ := by
  let Bad : Set MeshPath := {f | f spatialMeshTimeZero ≠ 0}
  have hBad : μ Bad = 0 := ae_iff.mp hZero
  have hSub : (closure (anchoredSpatialMeshBounded ρ L))ᶜ ⊆ Bad ∪ (spatialGeometricMeshBounded ρ L)ᶜ := by
    intro f hf
    by_contra hn
    have hStart : f spatialMeshTimeZero = 0 := Classical.byContradiction fun hz => hn (Or.inl hz)
    have hMesh : f ∈ spatialGeometricMeshBounded ρ L :=
      Classical.byContradiction fun hm => hn (Or.inr hm)
    exact hf (subset_closure ⟨hStart, hMesh⟩)
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans_eq (by rw [hBad, zero_add]))

private abbrev spatialMeshRatio : ℝ := 7 / 8

/-- The exact ratio of summing spatial increment tails over the mesh. -/
def continuousSpatialMeshUnionRate : ℝ := 32 * ((1 / 2 : ℝ)^12 / spatialMeshRatio^24)

/-- Adjacent increments on one event of the original probability space
bound mesh failure intersected with that event. -/
theorem continuousSpatial_mesh_compl_le_on_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → MeshPath) (S : Set Ω)
    (C : ℝ) (hC : 0 ≤ C)
    (hTail : ∀ (k : ℕ) (i : Fin (32^k)) (v : ℝ), 0 < v →
      μ (S ∩ {x | v ≤ |F x (spatialMeshTime k (i.val + 1)) -
        F x (spatialMeshTime k i.val)|}) ≤ ENNReal.ofReal (C * (1 / 2 : ℝ)^(12*k) / v^24))
    (L : ℝ) (hL : 0 < L) :
    μ (S ∩ (F ⁻¹' (spatialGeometricMeshBounded (7 / 8) L)ᶜ)) ≤
      ENNReal.ofReal ((C / L^24) * (1 - continuousSpatialMeshUnionRate)⁻¹) := by
  let ρ : ℝ := spatialMeshRatio
  let q := continuousSpatialMeshUnionRate
  have hq : 0 ≤ q := by dsimp [q, continuousSpatialMeshUnionRate, spatialMeshRatio]; positivity
  have hq₁ : q < 1 := ordinarySpatialMesh_union_factor_lt_one
  let A (k : ℕ) (i : Fin (32 ^ k)) : Set Ω :=
    S ∩ {x | L * ρ^k ≤
      |F x (spatialMeshTime k (i.val + 1)) - F x (spatialMeshTime k i.val)|}
  have hSub : S ∩ (F ⁻¹' (spatialGeometricMeshBounded ρ L)ᶜ) ⊆ ⋃ k, ⋃ i, A k i := by
    rintro x ⟨hxS, hx⟩
    by_contra hn
    apply hx
    intro k i hi
    have hMiss : x ∉ A k ⟨i, hi⟩ := fun h => hn
      (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨i, hi⟩, h⟩⟩)
    apply (lt_of_not_ge ?_).le
    intro h
    exact hMiss ⟨hxS, h⟩
  let D (k : ℕ) := C * (1 / 2 : ℝ)^(12*k) / (L * ρ^k)^24
  have hEdge (k : ℕ) (i : Fin (32 ^ k)) : μ (A k i) ≤ ENNReal.ofReal (D k) :=
    hTail k i _ (by dsimp [ρ, spatialMeshRatio]; positivity)
  have hScale (k : ℕ) : μ (⋃ i, A k i) ≤ ENNReal.ofReal ((C / L^24) * q^k) := by
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum (hEdge k)).trans_eq ?_)
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    dsimp [D]
    rw [mul_pow]
    calc
      _ = (C / L^24) * ((32 : ℝ)^k * ((1 / 2 : ℝ)^(12*k) / (ρ^k)^24)) := by
        have hρ : ρ ≠ 0 := by norm_num [ρ]
        field_simp [hL.ne', hρ]
      _ = _ := by
        rw [show ρ = 7 / 8 by rfl, ordinarySpatialMesh_union_rate]
        rfl
  calc
    μ _ ≤ μ (⋃ k, ⋃ i, A k i) := measure_mono hSub
    _ ≤ ∑' k : ℕ, μ (⋃ i, A k i) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal ((C / L^24) * q^k) := ENNReal.tsum_le_tsum hScale
    _ = _ := by
      have hGeom : Summable (fun k : ℕ => q^k) := summable_geometric_of_lt_one hq hq₁
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (hGeom.mul_left (C / L^24)),
        hGeom.tsum_mul_left, tsum_geometric_of_lt_one hq hq₁]

/-- Mesh failure on the original space is bounded by the exceptional
event mass and the sum of the conditional spatial increment tails. -/
theorem continuousSpatial_mesh_compl_le_of_good_event {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (F : Ω → MeshPath) (S : Set Ω)
    (C : ℝ) (hC : 0 ≤ C)
    (hTail : ∀ (k : ℕ) (i : Fin (32^k)) (v : ℝ), 0 < v →
      μ (S ∩ {x | v ≤ |F x (spatialMeshTime k (i.val + 1)) -
        F x (spatialMeshTime k i.val)|}) ≤ ENNReal.ofReal (C * (1 / 2 : ℝ)^(12*k) / v^24))
    (L : ℝ) (hL : 0 < L) :
    μ (F ⁻¹' (spatialGeometricMeshBounded (7 / 8) L)ᶜ) ≤ μ Sᶜ +
      ENNReal.ofReal ((C / L^24) * (1 - continuousSpatialMeshUnionRate)⁻¹) := by
  let B := F ⁻¹' (spatialGeometricMeshBounded (7 / 8) L)ᶜ
  have hSub : B ⊆ Sᶜ ∪ (S ∩ B) := by
    intro x hx
    by_cases h : x ∈ S
    · exact Or.inr ⟨h, hx⟩
    · exact Or.inl h
  exact (measure_mono hSub).trans ((measure_union_le _ _).trans
    (add_le_add le_rfl (continuousSpatial_mesh_compl_le_on_event μ F S C hC hTail L hL)))

private theorem spatialPath_finite_prefix_tight (μ : ℕ → ProbabilityMeasure MeshPath) (N : ℕ) :
    IsTightMeasureSet ((fun n => (μ n : Measure MeshPath)) '' Iio N) := by
  induction N with
  | zero =>
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    refine ⟨∅, isCompact_empty, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (Nat.not_lt_zero n hn).elim
  | succ N hN =>
    apply (hN.union (isTightMeasureSet_singleton (μ := (μ N : Measure MeshPath)))).subset
    rintro _ ⟨n, hn, rfl⟩
    rcases (Nat.lt_succ_iff_lt_or_eq).mp hn with hlt | rfl
    · exact Or.inl ⟨n, hlt, rfl⟩
    · exact Or.inr rfl

/-- Eventual mesh tail control suffices, using compactness for the finite
prefix of actual probability laws. -/
theorem continuousSpatial_path_tight_of_eventual_mesh_tail
    (μ : ℕ → ProbabilityMeasure MeshPath) (ρ : ℝ) (hρ : 0 ≤ ρ) (hρ₁ : ρ < 1)
    (hZero : ∀ n, ∀ᵐ f ∂(μ n : Measure MeshPath), f spatialMeshTimeZero = 0)
    (hTail : ∀ ε : ℝ≥0∞, 0 < ε → ∃ L : ℝ, 0 ≤ L ∧ ∀ᶠ n in Filter.atTop,
      (μ n : Measure MeshPath) (spatialGeometricMeshBounded ρ L)ᶜ ≤ ε) :
    IsTightMeasureSet (range fun n => (μ n : Measure MeshPath)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨L, hL, hEventually⟩ := hTail ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hEventually
  obtain ⟨K, hK, hPrefix⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (spatialPath_finite_prefix_tight μ N)
      ε hε
  let H := closure (anchoredSpatialMeshBounded ρ L)
  refine ⟨K ∪ H, hK.union (isCompact_closure_anchoredSpatialMeshBounded hL hρ hρ₁), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans (hPrefix _ ⟨n, hn, rfl⟩)
  calc
    (μ n : Measure MeshPath) (K ∪ H)ᶜ ≤ (μ n : Measure MeshPath) Hᶜ :=
      measure_mono (compl_subset_compl.mpr subset_union_right)
    _ ≤ (μ n : Measure MeshPath) (spatialGeometricMeshBounded ρ L)ᶜ :=
      measure_closure_anchoredMesh_compl_le (μ n : Measure MeshPath) ρ L (hZero n)
    _ ≤ ε := hN n (Nat.le_of_not_gt hn)

/-- On the original sequence of sample spaces, geometric tails on a good
event of arbitrarily high probability imply tightness of the image laws. -/
theorem continuousSpatial_path_tight_map_of_eventual_good_event
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, ProbabilityMeasure (Ω n)) (F : ∀ n, Ω n → MeshPath)
    (hF : ∀ n, Measurable (F n))
    (hZero : ∀ n, ∀ᵐ x ∂(μ n : Measure (Ω n)), F n x spatialMeshTimeZero = 0)
    (hTail : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∃ S : Set (Ω n),
      (μ n : Measure (Ω n)) Sᶜ ≤ ENNReal.ofReal δ ∧
      ∀ (k : ℕ) (i : Fin (32^k)) (v : ℝ), 0 < v →
        (μ n : Measure (Ω n)) (S ∩ {x | v ≤ |F n x (spatialMeshTime k (i.val + 1)) -
          F n x (spatialMeshTime k i.val)|}) ≤ ENNReal.ofReal (C * (1 / 2 : ℝ)^(12*k) / v^24)) :
    IsTightMeasureSet (range fun n => ((μ n).map (F n) : Measure MeshPath)) := by
  apply continuousSpatial_path_tight_of_eventual_mesh_tail (fun n => (μ n).map (F n)) (7 / 8)
    (by norm_num) (by norm_num)
  · intro n
    apply (ae_map_iff (hF n).aemeasurable ?_).2 (hZero n)
    exact (isClosed_eq (continuous_eval_const _) continuous_const).measurableSet
  · intro ε hε
    by_cases hTop : ε = ∞
    · exact ⟨0, le_rfl, Eventually.of_forall fun n => hTop.symm ▸ le_top⟩
    let δ := ε.toReal / 2
    have hδ : 0 < δ := half_pos (ENNReal.toReal_pos hε.ne' hTop)
    obtain ⟨C, hC, hGood⟩ := hTail δ hδ
    let A := C * (1 - continuousSpatialMeshUnionRate)⁻¹
    have hA : 0 ≤ A := by
      exact mul_nonneg hC (inv_nonneg.mpr (sub_nonneg.mpr ordinarySpatialMesh_union_factor_lt_one.le))
    let L := A / δ + 1
    have hL₁ : 1 ≤ L := le_add_of_nonneg_left (div_nonneg hA hδ.le)
    have hL : 0 < L := zero_lt_one.trans_le hL₁
    have hAPow : A / L^24 ≤ δ := by
      apply (div_le_iff₀ (pow_pos hL _)).2
      have hLPow : L ≤ L^24 := by
        conv_lhs => rw [← pow_one L]
        exact pow_le_pow_right₀ hL₁ (by decide)
      have hAL : A ≤ δ * L := by
        dsimp [L]
        rw [mul_add, mul_one, mul_comm δ, div_mul_cancel₀ _ hδ.ne']
        linarith
      exact hAL.trans (mul_le_mul_of_nonneg_left hLPow hδ.le)
    refine ⟨L, hL.le, ?_⟩
    filter_upwards [hGood] with n hn
    obtain ⟨S, hS, hInc⟩ := hn
    rw [(μ n).map_apply' (hF n).aemeasurable (isClosed_spatialGeometricMeshBounded _ _).measurableSet.compl]
    have hBound := continuousSpatial_mesh_compl_le_of_good_event (μ n : Measure (Ω n))
      (F n) S C hC hInc L hL
    have hRate : (C / L^24) * (1 - continuousSpatialMeshUnionRate)⁻¹ = A / L^24 := by
      dsimp [A]
      ring
    rw [hRate] at hBound
    calc
      _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ :=
        hBound.trans (add_le_add hS (ENNReal.ofReal_le_ofReal hAPow))
      _ = ε := by
        rw [← ENNReal.ofReal_add hδ.le hδ.le, add_halves, ENNReal.ofReal_toReal hTop]

end WP.V5.Brownian.BC
