import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.SpecificLimits.Basic

/-! The scalar negative-resolvent functions on the spectrum of the positive
shifted inverse span a uniformly dense space of continuous real tests. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open scoped Topology NNReal

namespace WP.V5.Spectral.SchulzeExact

abbrev InverseSpectrumInterval := Set.Icc (0 : ℝ) 1

/-- The scalar function turning `(A + 1)⁻¹` into `(A + 1 + a)⁻¹`. -/
def shiftedInverseTest (a : ℝ≥0) : C(InverseSpectrumInterval, ℝ) :=
  ⟨fun x => x.val / (1 + (a : ℝ) * x.val),
    continuous_subtype_val.div (continuous_const.add (continuous_const.mul continuous_subtype_val))
      fun x => ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.property x.property.1))⟩

private theorem shiftedInverseTest_at_zero : shiftedInverseTest 0 =
    (ContinuousMap.id ℝ).restrict InverseSpectrumInterval := by
  ext x
  simp [shiftedInverseTest]

private theorem shiftedInverseTest_nonneg (a : ℝ≥0) (x : InverseSpectrumInterval) :
    0 ≤ shiftedInverseTest a x :=
  div_nonneg x.property.1
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.property x.property.1)).le

private theorem shiftedInverseTest_le_one (a : ℝ≥0) (x : InverseSpectrumInterval) :
    shiftedInverseTest a x ≤ 1 := by
  change x.val / (1 + (a : ℝ) * x.val) ≤ 1
  exact (div_le_one (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.property x.property.1))).2
    (x.property.2.trans (le_add_of_nonneg_right (mul_nonneg a.property x.property.1)))

private theorem shiftedInverseTest_sub (a b : ℝ≥0) :
    shiftedInverseTest a - shiftedInverseTest b =
      ((b : ℝ) - a) • (shiftedInverseTest a * shiftedInverseTest b) := by
  ext x
  change x.val / (1 + (a : ℝ) * x.val) - x.val / (1 + (b : ℝ) * x.val) =
    ((b : ℝ) - a) * (x.val / (1 + (a : ℝ) * x.val) * (x.val / (1 + (b : ℝ) * x.val)))
  have ha : 1 + (a : ℝ) * x.val ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg a.property x.property.1))
  have hb : 1 + (b : ℝ) * x.val ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg b.property x.property.1))
  rw [div_sub_div _ _ ha hb, div_mul_div_comm, ← mul_div_assoc]
  congr 1
  ring

private theorem shiftedInverseTest_continuous : Continuous shiftedInverseTest := by
  apply (LipschitzWith.of_dist_le_mul (K := 1) _).continuous
  intro a b
  rw [NNReal.coe_one, one_mul]
  apply (ContinuousMap.dist_le dist_nonneg).mpr
  intro x
  rw [dist_eq_norm, ← ContinuousMap.sub_apply, shiftedInverseTest_sub]
  change ‖((b : ℝ) - a) * (shiftedInverseTest a x * shiftedInverseTest b x)‖ ≤ dist a b
  rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_sub_comm (↑b : ℝ), ← Real.dist_eq]
  change dist a b * (‖shiftedInverseTest a x‖ * ‖shiftedInverseTest b x‖) ≤ dist a b
  rw [Real.norm_of_nonneg (shiftedInverseTest_nonneg a x),
    Real.norm_of_nonneg (shiftedInverseTest_nonneg b x)]
  apply mul_le_of_le_one_right dist_nonneg
  calc
    shiftedInverseTest a x * shiftedInverseTest b x ≤ 1 * shiftedInverseTest b x :=
      mul_le_mul_of_nonneg_right (shiftedInverseTest_le_one a x) (shiftedInverseTest_nonneg b x)
    _ ≤ 1 := by simpa only [one_mul] using (shiftedInverseTest_le_one b x)

/-- Constants and the tests of the genuine negative resolvents linearly span a
uniformly dense subspace on the full shifted inverse spectrum. -/
theorem shiftedInverseTest_span_dense :
    closure ((Submodule.span ℝ (insert 1 (range shiftedInverseTest))) :
      Set C(InverseSpectrumInterval, ℝ)) = univ := by
  classical
  let S := insert (1 : C(InverseSpectrumInterval, ℝ)) (range shiftedInverseTest)
  let V := Submodule.span ℝ S
  let W := V.topologicalClosure
  have hClosed : IsClosed (W : Set C(InverseSpectrumInterval, ℝ)) :=
    V.isClosed_topologicalClosure
  have hGen (x) (hx : x ∈ S) : x ∈ W := V.le_topologicalClosure (Submodule.subset_span hx)
  have hShift (a b : ℝ≥0) (hne : a ≠ b) : shiftedInverseTest a * shiftedInverseTest b ∈ W := by
    have h : (b : ℝ) - a ≠ 0 := sub_ne_zero.mpr (fun h => hne (Subtype.ext h.symm))
    have hf := W.smul_mem ((b : ℝ) - a)⁻¹
      (W.sub_mem (hGen _ (mem_insert_of_mem _ (mem_range_self a)))
        (hGen _ (mem_insert_of_mem _ (mem_range_self b))))
    rw [shiftedInverseTest_sub, smul_smul, inv_mul_cancel₀ h, one_smul] at hf
    exact hf
  have hSquare (a : ℝ≥0) : shiftedInverseTest a * shiftedInverseTest a ∈ W := by
    let b (n : ℕ) : ℝ≥0 := ⟨(a : ℝ) + 1 / ((n : ℝ) + 1), by positivity⟩
    have hb : Tendsto b atTop (𝓝 a) := by
      apply tendsto_subtype_rng.mpr
      change Tendsto (fun n : ℕ => (a : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a : ℝ))
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (a : ℝ)
      rwa [add_zero] at h
    have ht := tendsto_const_nhds.mul (shiftedInverseTest_continuous.continuousAt.tendsto.comp hb)
      (a := shiftedInverseTest a)
    apply hClosed.mem_of_tendsto ht
    exact Eventually.of_forall fun n => hShift a (b n) (by
      intro hn
      have hb : a < b n := by
        change (a : ℝ) < (a : ℝ) + 1 / ((n : ℝ) + 1)
        exact lt_add_of_pos_right _ (by positivity)
      exact hb.ne hn)
  have hPair (f) (hf : f ∈ S) (g) (hg : g ∈ S) : f * g ∈ W := by
    rcases mem_insert_iff.mp hf with (rfl | ⟨a,rfl⟩)
    · simpa only [one_mul] using hGen g hg
    rcases mem_insert_iff.mp hg with (rfl | ⟨b,rfl⟩)
    · simpa only [mul_one] using hGen (shiftedInverseTest a) hf
    by_cases hab : a = b
    · subst b
      exact hSquare a
    · exact hShift a b hab
  have hSpan (f) (hf : f ∈ V) (g) (hg : g ∈ V) : f * g ∈ W := by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      induction hg using Submodule.span_induction with
      | mem y hy => exact hPair x hx y hy
      | zero => simpa only [mul_zero] using W.zero_mem
      | add y z _ _ hy hz => simpa only [mul_add] using W.add_mem hy hz
      | smul a y _ hy => simpa only [Algebra.mul_smul_comm] using W.smul_mem a hy
    | zero => simpa only [zero_mul] using W.zero_mem
    | add x y _ _ hx hy => simpa only [add_mul] using W.add_mem hx hy
    | smul a x _ hx => simpa only [Algebra.smul_mul_assoc] using W.smul_mem a hx
  have hWf (f) (g) (hg : g ∈ V) (hf : f ∈ W) : f * g ∈ W :=
    closure_minimal (fun x hx => hSpan x hx g hg)
      (hClosed.preimage (continuous_id.mul continuous_const)) hf
  have hMul (f) (g) (hf : f ∈ W) (hg : g ∈ W) : f * g ∈ W :=
    closure_minimal (fun y hy => hWf f y hy hf)
      (hClosed.preimage (continuous_const.mul continuous_id)) hg
  let A : Subalgebra ℝ C(InverseSpectrumInterval, ℝ) :=
    { carrier := W
      mul_mem' := fun {f g} hf hg => hMul f g hf hg
      add_mem' := W.add_mem
      zero_mem' := W.zero_mem
      algebraMap_mem' := fun r => by
        rw [Algebra.algebraMap_eq_smul_one]
        exact W.smul_mem r (hGen 1 (mem_insert _ _)) }
  have hSep : A.SeparatesPoints := by
    intro x y hxy
    refine ⟨_, ⟨shiftedInverseTest 0, hGen _ (mem_insert_of_mem _ (mem_range_self 0)), rfl⟩, ?_⟩
    rw [shiftedInverseTest_at_zero]
    exact fun h => hxy (Subtype.ext h)
  have hFull := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hSep
  have he : A.topologicalClosure = A := SetLike.coe_injective hClosed.closure_eq
  rw [he] at hFull
  exact congrArg (fun B : Subalgebra ℝ C(InverseSpectrumInterval, ℝ) => (B : Set C(InverseSpectrumInterval, ℝ))) hFull

end WP.V5.Spectral.SchulzeExact
