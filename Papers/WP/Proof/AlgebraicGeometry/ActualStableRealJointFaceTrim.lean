import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFaceUnfold

/-! Compactly supported weights approximate a bounded pants box in every dimension. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Filter MeasureTheory Function
open scoped ENNReal Topology UpperHalfPlane MatrixGroups

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.GenuineChildCut WP.V5.BoundaryRelabelProposal WP.V5.Stage1.CoherentLift
open Leading


variable {g n : ℕ}

local notation "Z" => PositiveFNDomain g n
local notation "m" => positiveCoordinateMeasure g n

def box (g n : ℕ) (B : ℝ) : Set (PositiveFNDomain g n) :=
  Subtype.val ⁻¹' Icc ((0,0) : FNCoordinateSpace g n) (fun _ => B,fun _ => B)

theorem box_measurable (B : ℝ) : MeasurableSet (box g n B) :=
  measurableSet_Icc.preimage measurable_subtype_coe

theorem box_finite (B : ℝ) : m (box g n B) ≠ ∞ := by
  let K := Icc ((0,0) : FNCoordinateSpace g n) (fun _ => B,fun _ => B)
  rw [box,← Measure.map_apply measurable_subtype_coe measurableSet_Icc,
    positiveCoordinateMeasure_map]
  exact ((Measure.restrict_apply_le _ _).trans_lt
    (show IsCompact K from isCompact_Icc).measure_lt_top).ne

theorem compact_finite {K : Set Z} (hK : IsCompact K) : m K < ∞ := by
  have h := hK.image continuous_subtype_val
  have he : m K = m (Subtype.val ⁻¹' (Subtype.val '' K)) := by
    rw [preimage_image_eq _ Subtype.val_injective]
  rw [he,← Measure.map_apply measurable_subtype_coe h.measurableSet,
    positiveCoordinateMeasure_map]
  exact (Measure.restrict_apply_le _ _).trans_lt h.measure_lt_top

structure Trim (g n : ℕ) where
  w : PositiveFNDomain g n → ℝ≥0∞
  continuous : Continuous w
  bound : ∀ z, w z ≤ 1
  K : Set (PositiveFNDomain g n)
  compact : IsCompact K
  inside : support w ⊆ K

theorem Trim.integrable (t : Trim g n) : (∫⁻ z, t.w z ∂m) ≠ ∞ := by
  have h : t.w ≤ t.K.indicator 1 := by
    intro z
    by_cases hz : z ∈ t.K
    · rw [indicator_of_mem hz]; exact t.bound z
    rw [indicator_of_notMem hz]
    exact le_of_eq (notMem_support.mp (mt (@t.inside z) hz))
  apply ne_of_lt
  refine (lintegral_mono h).trans_lt ?_
  rw [lintegral_indicator_one t.compact.measurableSet]
  exact compact_finite t.compact

theorem trim_exists (B : ℝ) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ (t : Trim g n) (e : Z → ℝ≥0∞), Measurable e ∧ (∫⁻ z, e z ∂m) < δ ∧
      ∀ z ∈ box g n B, 1 ≤ t.w z + e z := by
  let _ : LocallyCompactSpace Z := (fnPositiveCone_open g n).locallyCompactSpace
  let _ : IsFiniteMeasureOnCompacts m := ⟨fun _ hk => compact_finite hk⟩
  obtain ⟨K,_,hK,hm⟩ :=
    (box_measurable B).exists_isCompact_sdiff_lt (box_finite (g := g) (n := n) B) hδ.ne'
  obtain ⟨f,hf,_,hcf,hb⟩ := exists_continuous_one_zero_of_isCompact hK isClosed_empty
    (disjoint_empty K)
  let w (z : Z) := ENNReal.ofReal (f z)
  have h₁ : ∀ z, w z ≤ 1 := fun z => ENNReal.ofReal_le_one.mpr (hb z).2
  have h₂ : support w ⊆ tsupport f := by
    apply Subset.trans _ (subset_tsupport f)
    intro z hz hf'
    exact hz (by simp only [w,hf',ENNReal.ofReal_zero])
  let U := box g n B \ K
  have hU : MeasurableSet U := (box_measurable _).diff hK.measurableSet
  refine ⟨⟨w,ENNReal.continuous_ofReal.comp f.continuous,h₁,tsupport f,hcf,h₂⟩,U.indicator 1,
    measurable_const.indicator hU,?_,?_⟩
  · rwa [lintegral_indicator_one hU]
  intro z hz
  by_cases hk : z ∈ K
  · refine le_add_right (le_of_eq ?_)
    change 1 = ENNReal.ofReal (f z)
    rw [hf hk,Pi.one_apply,ENNReal.ofReal_one]
  rw [indicator_of_mem (show z ∈ U from ⟨hz,hk⟩),Pi.one_apply]
  exact le_add_left le_rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Face
