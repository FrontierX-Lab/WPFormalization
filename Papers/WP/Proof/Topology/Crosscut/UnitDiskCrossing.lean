import Papers.WP.Proof.Topology.Crosscut.UnitDiskCoordinates
import Papers.WP.Proof.Topology.Crosscut.UnitSemicircle

noncomputable section
open Set Metric Schoenflies

namespace WP.Topology.DiskCrosscut

local notation "e" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

theorem unitInterval_interior_of_ne_endpoints {t : unitInterval}
    (hzero : t ≠ 0) (hone : t ≠ 1) : t ∈ Ioo (0 : unitInterval) 1 :=
  ⟨lt_of_le_of_ne (show 0 ≤ t from t.property.1) hzero.symm,
    lt_of_le_of_ne (show t ≤ 1 from t.property.2) hone⟩

/-- A simple arc from -1 to 1 through the open unit disk intersects every
continuous path through that disk from its upper to its lower boundary arc.
Both intersection parameters lie strictly between 0 and 1. -/
theorem unitDisk_crossing_upper_lower (a b : C(unitInterval, ℂ))
    (ha : Function.Injective a) (ha0 : a 0 = -1) (ha1 : a 1 = 1)
    (haint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖a t‖ < 1)
    (hbint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖b t‖ < 1)
    (hb0 : ‖b 0‖ = 1) (hb1 : ‖b 1‖ = 1)
    (hb0im : 0 < (b 0).im) (hb1im : (b 1).im < 0) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1, a s = b t := by
  let C : Set Plane := sphere 0 1
  let A : Set Plane := Set.range (planePath upperSemicircle)
  let P : Set Plane := Set.range (planePath a)
  have hA : IsArcBetween A (e (-1)) (e 1) := by
    simpa only [planePath_apply, upperSemicircle_zero, upperSemicircle_one] using
      range_isArcBetween (planePath upperSemicircle) ((e).injective.comp upperSemicircle_injective)
  have hP : IsArcBetween P (e (-1)) (e 1) := by
    simpa only [planePath_apply, ha0, ha1] using
      range_isArcBetween (planePath a) ((e).injective.comp ha)
  have hAC : A ⊆ C := by
    rintro z ⟨t, rfl⟩
    change e (upperSemicircle t) ∈ sphere (0 : Plane) 1
    simpa only [mem_sphere, dist_zero_right, complexPlane_norm] using upperSemicircle_norm t
  have hPC : P ∩ C ⊆ {e (-1), e 1} := by
    rintro z ⟨⟨t, rfl⟩, hz⟩
    by_cases ht0 : t = 0
    · simp only [ht0, planePath_apply, ha0, mem_insert_iff, true_or]
    by_cases ht1 : t = 1
    · simp only [ht1, planePath_apply, ha1, mem_insert_iff, mem_singleton_iff, or_true]
    have hlt := haint t (unitInterval_interior_of_ne_endpoints ht0 ht1)
    have heq : ‖a t‖ = 1 := by
      simpa only [C, mem_sphere, dist_zero_right, planePath_apply, complexPlane_norm] using hz
    exact (hlt.ne heq).elim
  have hPsub : P ⊆ C ∪ inside C := by
    rintro z ⟨t, rfl⟩
    by_cases ht0 : t = 0
    · left
      simp [C, ht0, ha0]
    by_cases ht1 : t = 1
    · left
      simp [C, ht1, ha1]
    · right
      rw [show C = sphere (0 : Plane) 1 from rfl, inside_unitSphere]
      simpa only [mem_ball, dist_zero_right, planePath_apply, complexPlane_norm] using
        haint t (unitInterval_interior_of_ne_endpoints ht0 ht1)
  have hconv : Convex ℝ (inside C) := by
    rw [show C = sphere (0 : Plane) 1 from rfl, inside_unitSphere]
    exact convex_ball 0 1
  have hb : ∀ t ∈ Ioo (0 : unitInterval) 1, planePath b t ∈ inside C := by
    intro t ht
    rw [show C = sphere (0 : Plane) 1 from rfl, inside_unitSphere]
    simpa only [mem_ball, dist_zero_right, planePath_apply, complexPlane_norm] using hbint t ht
  have hzero : planePath b 0 ∈ A := by
    have hmem : b 0 ∈ Set.range upperSemicircle := by
      rw [upperSemicircle_range]
      exact ⟨hb0, hb0im.le⟩
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, congrArg (e) hs⟩
  have hzeroP : planePath b 0 ≠ e (-1) := by
    intro he
    have him := congrArg Complex.im ((e).injective he)
    simp only [Complex.neg_im, Complex.one_im, neg_zero] at him
    linarith
  have hzeroQ : planePath b 0 ≠ e 1 := by
    intro he
    have him := congrArg Complex.im ((e).injective he)
    simp only [Complex.one_im] at him
    linarith
  have honeC : planePath b 1 ∈ C := by
    simpa only [C, mem_sphere, dist_zero_right, planePath_apply, complexPlane_norm] using hb1
  have honeA : planePath b 1 ∉ A := by
    rintro ⟨s, hs⟩
    have he : upperSemicircle s = b 1 := (e).injective hs
    have him : 0 ≤ (b 1).im := by rw [← he, upperSemicircle_im]; positivity
    linarith
  obtain ⟨t, ht, s, hs⟩ := jordan_arc_crossing unitSphere_isJordan hA hP
    hAC hPC hPsub hconv (planePath b) hb hzero hzeroP hzeroQ honeC honeA
  have he : a s = b t := (e).injective hs
  have hs0 : s ≠ 0 := by
    intro hs0
    have hn : ‖a s‖ = 1 := by simp [hs0, ha0]
    rw [he] at hn
    exact (hbint t ht).ne hn
  have hs1 : s ≠ 1 := by
    intro hs1
    have hn : ‖a s‖ = 1 := by simp [hs1, ha1]
    rw [he] at hn
    exact (hbint t ht).ne hn
  exact ⟨s, unitInterval_interior_of_ne_endpoints hs0 hs1, t, ht, he⟩

/-- Reversal preserves the strict interior of the parameter interval. -/
theorem symm_mem_Ioo {t : unitInterval} (ht : t ∈ Ioo (0 : unitInterval) 1) :
    unitInterval.symm t ∈ Ioo (0 : unitInterval) 1 := by
  change 0 < 1 - t.val ∧ 1 - t.val < 1
  exact ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩

/-- The crossing conclusion is independent of the orientation of the second
path. The strict sign condition says exactly that its boundary endpoints lie
in opposite open semicircles. -/
theorem unitDisk_crossing (a b : C(unitInterval, ℂ))
    (ha : Function.Injective a) (ha0 : a 0 = -1) (ha1 : a 1 = 1)
    (haint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖a t‖ < 1)
    (hbint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖b t‖ < 1)
    (hb0 : ‖b 0‖ = 1) (hb1 : ‖b 1‖ = 1)
    (hopposite : (b 0).im * (b 1).im < 0) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1, a s = b t := by
  rcases mul_neg_iff.mp hopposite with ⟨hpos, hneg⟩ | ⟨hneg, hpos⟩
  · exact unitDisk_crossing_upper_lower a b ha ha0 ha1 haint hbint hb0 hb1 hpos hneg
  · let br : C(unitInterval, ℂ) :=
      ⟨fun t => b (unitInterval.symm t), b.continuous.comp unitInterval.continuous_symm⟩
    have hr0 : br 0 = b 1 := by simp [br]
    have hr1 : br 1 = b 0 := by simp [br]
    have hrint : ∀ t ∈ Ioo (0 : unitInterval) 1, ‖br t‖ < 1 :=
      fun t ht => hbint _ (symm_mem_Ioo ht)
    obtain ⟨s, hs, t, ht, he⟩ := unitDisk_crossing_upper_lower a br ha ha0 ha1 haint hrint
      (by rw [hr0]; exact hb1) (by rw [hr1]; exact hb0)
      (by rw [hr0]; exact hpos) (by rw [hr1]; exact hneg)
    exact ⟨s, hs, unitInterval.symm t, symm_mem_Ioo ht, he⟩

/-- Closed-disk formulation used by compactified hyperbolic lifts. The paths
are actual continuous maps into the actual closed unit disk. Only the first
path is required to be injective. -/
theorem closedUnitDisk_crossing (a b : C(unitInterval, closedBall (0 : ℂ) 1))
    (ha : Function.Injective a) (ha0 : (a 0).val = -1) (ha1 : (a 1).val = 1)
    (haint : ∀ t ∈ Ioo (0 : unitInterval) 1, (a t).val ∈ ball (0 : ℂ) 1)
    (hbint : ∀ t ∈ Ioo (0 : unitInterval) 1, (b t).val ∈ ball (0 : ℂ) 1)
    (hb0 : (b 0).val ∈ sphere (0 : ℂ) 1) (hb1 : (b 1).val ∈ sphere (0 : ℂ) 1)
    (hopposite : (b 0).val.im * (b 1).val.im < 0) :
    ∃ s ∈ Ioo (0 : unitInterval) 1, ∃ t ∈ Ioo (0 : unitInterval) 1, a s = b t := by
  let ac : C(unitInterval, ℂ) := ⟨fun t => (a t).val, continuous_subtype_val.comp a.continuous⟩
  let bc : C(unitInterval, ℂ) := ⟨fun t => (b t).val, continuous_subtype_val.comp b.continuous⟩
  obtain ⟨s, hs, t, ht, he⟩ := unitDisk_crossing ac bc (Subtype.val_injective.comp ha) ha0 ha1
    (fun t ht => by simpa only [ac, ContinuousMap.coe_mk, mem_ball, dist_zero_right] using haint t ht)
    (fun t ht => by simpa only [bc, ContinuousMap.coe_mk, mem_ball, dist_zero_right] using hbint t ht)
    (by simpa only [bc, ContinuousMap.coe_mk, mem_sphere, dist_zero_right] using hb0)
    (by simpa only [bc, ContinuousMap.coe_mk, mem_sphere, dist_zero_right] using hb1) hopposite
  exact ⟨s, hs, t, ht, Subtype.ext he⟩

end WP.Topology.DiskCrosscut
