import Papers.WP.Proof.RandomGeometry.V5BCNative.PhysicalContourLeafRank
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Count

/-! The original ceiling marks are exactly uniform on all cusp ranks.
Along the finite height limit their ordinary retained marks arrive at
the same uniform contour times. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Set MeasureTheory Filter
open scoped unitInterval Topology ENNReal

namespace WP.V5.Brownian.BC

open Common WPQStarClassCoupling

/-- BC's ceiling mark, indexed from zero. At the null endpoint zero
the first rank is used. The last rank is the distinguished origin. -/
def originalFullCuspRank (N : ℕ) (u : I) : Fin (N+2) :=
  Fin.ofNat (N+2) (⌈((N+2:ℕ):ℝ)*(u:ℝ)⌉₊-1)

private theorem originalFullCuspRank_val (N : ℕ) (u : I) :
    (originalFullCuspRank N u).val = ⌈((N+2:ℕ):ℝ)*(u:ℝ)⌉₊-1 := by
  have hC : ⌈((N+2:ℕ):ℝ)*(u:ℝ)⌉₊ ≤ N+2 := Nat.ceil_le.mpr
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left u.property.2 (Nat.cast_nonneg (N+2)))
  rw [originalFullCuspRank,Fin.val_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem measurable_originalFullCuspRank (N : ℕ) : Measurable (originalFullCuspRank N) :=
  (measurable_of_countable (Fin.ofNat (N+2))).comp ((Nat.measurable_ceil.comp
    (measurable_const.mul measurable_subtype_coe)).sub_const 1)

private theorem original_cusp_rank_endpoint_le_one (N : ℕ) (i : Fin (N+2)) :
    ((i.val+1:ℕ):ℝ)/((N+2:ℕ):ℝ) ≤ 1 := by
  apply (div_le_one (by positivity)).mpr
  exact_mod_cast i.isLt

/-- The two independent uniform times in Proposition 43 give exact
independent uniform cusp labels by this one-mark pushforward. -/
theorem originalFullCuspRank_map_uniform (N : ℕ) :
    (volume : Measure I).map (originalFullCuspRank N) =
      (((N+2:ℕ):ℝ≥0∞)⁻¹) • Measure.count := by
  apply Measure.ext_of_singleton
  intro i
  let M := ((N+2:ℕ):ℝ)
  have hM : 0 < M := by dsimp [M]; positivity
  let l : I := ⟨(i.val:ℝ)/M,⟨by positivity,
    (div_le_one hM).mpr (Nat.cast_le.mpr i.isLt.le)⟩⟩
  let r : I := ⟨((i.val+1:ℕ):ℝ)/M,⟨by positivity,original_cusp_rank_endpoint_le_one N i⟩⟩
  have hLength : (r:ℝ)-(l:ℝ) = 1/M := by
    dsimp only [r,l]
    push_cast
    ring
  have hVol : (volume : Measure I) ((originalFullCuspRank N) ⁻¹' {i}) = ENNReal.ofReal (1/M) := by
    by_cases hI : i.val = 0
    · have he : (originalFullCuspRank N) ⁻¹' {i} = Icc l r := by
        ext u
        simp only [mem_preimage,mem_singleton_iff,Fin.ext_iff,originalFullCuspRank_val]
        rw [hI,show ⌈M*(u:ℝ)⌉₊-1 = 0 ↔ ⌈M*(u:ℝ)⌉₊ ≤ 1 by omega,Nat.ceil_le,Nat.cast_one]
        change M*(u:ℝ) ≤ 1 ↔ (i.val:ℝ)/M ≤ (u:ℝ) ∧ (u:ℝ) ≤ ((i.val+1:ℕ):ℝ)/M
        rw [hI,Nat.zero_add,Nat.cast_zero,zero_div,Nat.cast_one,and_iff_right u.property.1,
          le_div_iff₀ hM,mul_comm]
      rw [he,unitInterval.volume_Icc,hLength]
    · have he : (originalFullCuspRank N) ⁻¹' {i} = Ioc l r := by
        ext u
        simp only [mem_preimage,mem_singleton_iff,Fin.ext_iff,originalFullCuspRank_val]
        change ⌈M*(u:ℝ)⌉₊-1 = i.val ↔ _
        rw [show ⌈M*(u:ℝ)⌉₊-1 = i.val ↔ ⌈M*(u:ℝ)⌉₊ = i.val+1 by omega,
          Nat.ceil_eq_iff (Nat.succ_ne_zero _),Nat.succ_sub_one]
        change (i.val:ℝ) < M*(u:ℝ) ∧ M*(u:ℝ) ≤ ((i.val+1:ℕ):ℝ) ↔
          (i.val:ℝ)/M < (u:ℝ) ∧ (u:ℝ) ≤ ((i.val+1:ℕ):ℝ)/M
        rw [div_lt_iff₀ hM,le_div_iff₀ hM,mul_comm M (u:ℝ)]
      rw [he,unitInterval.volume_Ioc,hLength]
  rw [Measure.map_apply (measurable_originalFullCuspRank N) (measurableSet_singleton i),hVol,
    Measure.smul_apply,Measure.count_singleton,smul_eq_mul,mul_one,
    ENNReal.ofReal_div_of_pos hM,ENNReal.ofReal_one,one_div]
  congr 1
  exact ENNReal.ofReal_natCast (N+2)

/-- The mark's discrete rank differs from its exact uniform time by
at most one rank cell. -/
theorem originalFullCuspRank_time_error (N : ℕ) (u : I) :
    let M := ((N+2:ℕ):ℝ)
    |((originalFullCuspRank N u).val:ℝ)/M-(u:ℝ)| ≤ 1/M := by
  intro M
  have hM : 0 < M := by dsimp [M]; positivity
  let c := ⌈M*(u:ℝ)⌉₊
  let i := (originalFullCuspRank N u).val
  have hi : i = c-1 := originalFullCuspRank_val N u
  have hC₀ : (i:ℝ) ≤ M*(u:ℝ) := by
    rcases eq_or_ne c 0 with hc | hc
    · have hz : i = 0 := by omega
      rw [hz,Nat.cast_zero]
      exact mul_nonneg hM.le u.property.1
    · have hx : (i:ℝ) < M*(u:ℝ) := by
        rw [hi]
        exact ((Nat.ceil_eq_iff hc).mp (show ⌈M*(u:ℝ)⌉₊ = c from rfl)).1
      exact hx.le
  have hC₁ : M*(u:ℝ) ≤ (i:ℝ)+1 := by
    have hc : c ≤ i+1 := by omega
    have he : (c:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hc
    exact (Nat.le_ceil (M*(u:ℝ))).trans he
  change |(i:ℝ)/M-(u:ℝ)| ≤ 1/M
  rw [show (i:ℝ)/M-(u:ℝ) = ((i:ℝ)-M*(u:ℝ))/M by field_simp [hM.ne'],
    abs_div,abs_of_pos hM]
  apply div_le_div_of_nonneg_right _ hM.le
  rw [abs_of_nonpos (sub_nonpos.mpr hC₀)]
  linarith only [hC₁]

/-- Pushing the two independent Lebesgue marks through the genuine
ceiling ranks gives the product of the two uniform full-cusp laws. -/
theorem originalFullCuspRank_pair_map_uniform (N : ℕ) :
    (volume : Measure (I×I)).map (Prod.map (originalFullCuspRank N) (originalFullCuspRank N)) =
      ((((N+2:ℕ):ℝ≥0∞)⁻¹) • Measure.count).prod
        ((((N+2:ℕ):ℝ≥0∞)⁻¹) • Measure.count) := by
  rw [←originalFullCuspRank_map_uniform N]
  exact (Measure.map_prod_map (volume : Measure I) (volume : Measure I)
    (measurable_originalFullCuspRank N) (measurable_originalFullCuspRank N)).symm

private theorem original_full_cusp_rank_cell_tendsto
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop) :
    Tendsto (fun n => 1 / ((size n:ℝ)+2)) atTop (𝓝 0) := by
  simp only [one_div]
  apply tendsto_inv_atTop_zero.comp
  exact tendsto_atTop_add_const_right _ 2 (tendsto_natCast_atTop_atTop.comp hSize)

/-- Along cofinal original sizes the distinguished last cusp occurs
only finitely often for every fixed uniform time below one. -/
theorem eventually_originalFullCuspRank_retained
    (size : ℕ → ℕ) (hSize : Tendsto size atTop atTop)
    (u : I) (hu : u < (1:I)) :
    ∀ᶠ n in atTop, (originalFullCuspRank (size n) u).val < size n+1 := by
  have hu' : (u:ℝ) < 1 := hu
  have hSmall : 0 < (1-(u:ℝ))/2 := half_pos (sub_pos.mpr hu')
  filter_upwards [(original_full_cusp_rank_cell_tendsto size hSize).eventually (Iio_mem_nhds hSmall)]
    with n hn
  let i := originalFullCuspRank (size n) u
  have hi := i.isLt
  change i.val < size n+1
  by_contra! h
  have hI : i.val = size n+1 := by omega
  have hE := (abs_le.mp (originalFullCuspRank_time_error (size n) u)).2
  change (i.val:ℝ)/(((size n+2:ℕ):ℝ))-(u:ℝ) ≤ 1/(((size n+2:ℕ):ℝ)) at hE
  rw [hI] at hE
  push_cast at hE
  have hOne : ((size n:ℝ)+1)/((size n:ℝ)+2) = 1-1/((size n:ℝ)+2) := by
    field_simp
    ring
  rw [hOne] at hE
  linarith only [hE,hn]

/-- A retained original rank. The last ordinary rank is used on the
event where the full mark chooses the extra distinguished origin. -/
def originalRetainedCuspRank (N : ℕ) (u : I) : Fin (N+1) :=
  ⟨min (originalFullCuspRank N u).val N,(Nat.min_le_right _ _).trans_lt (Nat.lt_succ_self _)⟩

/-- For each uniform time below one the original full-rank choice is
eventually retained and its actual ordinary visit time converges
to that same time, with no change to the sampled finite tree. -/
theorem actual_original_cusp_rank_time_tendsto
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop) (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val) atTop (𝓝 C))
    (u : I) (hu : u < (1:I)) :
    Tendsto (fun n => actualFiniteContourLeafTimes (tree n).val.1.numLeaves (tree n)
      (originalRetainedCuspRank (tree n).val.1.numLeaves u)) atTop (𝓝 u) := by
  let N (n : ℕ) := (tree n).val.1.numLeaves
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hh : 0 < ε/2 := half_pos hε
  filter_upwards [eventually_actual_leaf_time_near_full_cusp_rank tree hSize C hHeight (ε/2) hh,
    eventually_originalFullCuspRank_retained N hSize u hu,
    (original_full_cusp_rank_cell_tendsto N hSize).eventually (Iio_mem_nhds hh)] with n hRank hRet hDelta
  let i := originalRetainedCuspRank (N n) u
  let j := originalFullCuspRank (N n) u
  have hIdx : i.val = j.val := Nat.min_eq_left (Nat.le_of_lt_succ hRet)
  have hB := hRank i
  change |(actualFiniteContourLeafTimes (N n) (tree n) i:ℝ)-(i.val:ℝ)/((N n:ℝ)+2)| < ε/2 at hB
  rw [hIdx] at hB
  have hA := originalFullCuspRank_time_error (N n) u
  change |(j.val:ℝ)/(((N n+2:ℕ):ℝ))-(u:ℝ)| ≤ 1/(((N n+2:ℕ):ℝ)) at hA
  push_cast at hA
  change |(actualFiniteContourLeafTimes (N n) (tree n) i:ℝ)-(u:ℝ)| < ε
  refine (abs_sub_le _ ((j.val:ℝ)/((N n:ℝ)+2)) _).trans_lt ?_
  linarith only [hB,hA,hDelta]

/-- The retained-time readout holds for Lebesgue-almost every one of
the same uniform marks used in the exact full-cusp sampling law. -/
theorem ae_actual_original_cusp_rank_time_tendsto
    (tree : ℕ → StrictFiniteTree 0)
    (hSize : Tendsto (fun n => (tree n).val.1.numLeaves) atTop atTop) (C : C(I,ℝ))
    (hHeight : Tendsto (fun n => finiteNormalizedContourHeight (tree n).val) atTop (𝓝 C)) :
    ∀ᵐ u ∂(volume : Measure I), Tendsto (fun n => actualFiniteContourLeafTimes (tree n).val.1.numLeaves (tree n)
      (originalRetainedCuspRank (tree n).val.1.numLeaves u)) atTop (𝓝 u) := by
  have h : ∀ᵐ u ∂(volume : Measure I), u ≠ (1:I) := by rw [ae_iff]; simp
  filter_upwards [h] with u hu
  exact actual_original_cusp_rank_time_tendsto tree hSize C hHeight u (lt_of_le_of_ne u.property.2 hu)

end WP.V5.Brownian.BC
