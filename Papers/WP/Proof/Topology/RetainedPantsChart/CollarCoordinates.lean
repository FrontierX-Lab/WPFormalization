import Papers.WP.Proof.Topology.StandardModelHalfAtlas
import Papers.WP.Proof.Local.ConformalWitness.ModelDictionaryCandidate.PlanarBoundaryCollapse

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Function Topology
open scoped unitInterval

namespace WP.Topology.RetainedPantsChart
open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive
open WP.Topology.StandardOrientable
open WP.Topology.CanonicalOrientableBoundary
open WP.Topology.PartialMatchingClassification
open LeanEval.Topology.ClassificationOfSurfaces

private abbrev Disk := Complex.ClosedUnitDisc

def diskPolar (t r : unitInterval) : Disk :=
  ⟨(r.val : ℂ) * (circleParam t.val).val, by
    have hs := mem_sphere_zero_iff_norm.mp (circleParam t.val).property
    rw [mem_closedBall_zero_iff, norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg r.property.1]
    exact r.property.2⟩

theorem norm_diskPolar (t r : unitInterval) : ‖(diskPolar t r).val‖ = r.val := by
  have hs := mem_sphere_zero_iff_norm.mp (circleParam t.val).property
  simp only [diskPolar, norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r.property.1]

theorem continuous_diskPolar : Continuous (fun z : unitInterval × unitInterval =>
    diskPolar z.1 z.2) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun z : unitInterval × unitInterval => (z.2.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun z : unitInterval × unitInterval => (circleParam z.1.val).val) :=
    continuous_subtype_val.comp (continuous_circleParam.comp (continuous_subtype_val.comp continuous_fst))
  exact h1.mul h2

theorem diskPolar_surjective : Function.Surjective
    (fun z : unitInterval × unitInterval => diskPolar z.1 z.2) := by
  intro z
  by_cases hz : z.val = 0
  · exact ⟨(0, 0), Subtype.ext (by simp [diskPolar, hz])⟩
  · let r : unitInterval := ⟨‖z.val‖, norm_nonneg _, mem_closedBall_zero_iff.mp z.property⟩
    have hn : (‖z.val‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    let w : sphere (0 : ℂ) 1 := ⟨z.val / (‖z.val‖ : ℂ), by
      apply mem_sphere_zero_iff_norm.mpr
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hz)]⟩
    obtain ⟨t, ht, htw⟩ := circleParam_surjOn (mem_univ w)
    refine ⟨(⟨t, ht⟩, r), Subtype.ext ?_⟩
    change (‖z.val‖ : ℂ) * (circleParam t).val = z.val
    rw [htw]
    change (‖z.val‖ : ℂ) * (z.val / (‖z.val‖ : ℂ)) = z.val
    field_simp

private theorem circleParam_normalize (t : unitInterval) :
    circleParam (normalizeEndpoint t).val = circleParam t.val := by
  by_cases ht : t = 1
  · subst t
    simpa [normalizeEndpoint] using circleParam_closes
  · simp [normalizeEndpoint, ht]

private theorem circleParam_eq_normalize_iff (s t : unitInterval) :
    circleParam s.val = circleParam t.val ↔ normalizeEndpoint s = normalizeEndpoint t := by
  rw [← circleParam_normalize s, ← circleParam_normalize t]
  constructor
  · intro he
    apply Subtype.ext
    exact circleParam_injOn
      ⟨(normalizeEndpoint s).property.1, (normalizeEndpoint_mem s).2⟩
      ⟨(normalizeEndpoint t).property.1, (normalizeEndpoint_mem t).2⟩ he
  · exact fun h => congrArg (fun x : unitInterval => circleParam x.val) h

theorem diskPolar_unit_boundary (t : unitInterval) :
    diskPolar t 1 = Complex.ClosedUnitDisc.bdyPtOfReal t.val := by
  apply Subtype.ext
  change (1 : ℂ) * (AddCircle.toCircle (t.val : AddCircle (1 : ℝ))).val =
    (Complex.ClosedUnitDisc.bdyPtOfReal t.val).val
  rw [one_mul, AddCircle.toCircle_apply_mk, div_one]
  rfl

/-- Positive radius and an interior angle make both raw polar coordinates unique. -/
theorem diskPolar_eq_coords {s t r k : I} (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1)
    (hr : 0 < (r : ℝ)) (he : diskPolar s r = diskPolar t k) : s = t ∧ r = k := by
  have hk : r = k := Subtype.ext (by
    simpa only [norm_diskPolar] using congrArg (fun z : Disk => ‖z.val‖) he)
  subst k
  have he' : circleParam s.val = circleParam t.val := by
    apply Subtype.ext
    apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne')
    exact congrArg Subtype.val he
  have hn := (circleParam_eq_normalize_iff s t).mp he'
  have hs : s ≠ 1 := fun h => hs1.ne (congrArg Subtype.val h)
  by_cases ht : t = 1
  · have hn' : s = 0 := by simpa [normalizeEndpoint, hs, ht] using hn
    exact (hs0.ne' (congrArg Subtype.val hn')).elim
  · exact ⟨by simpa [normalizeEndpoint, hs, ht] using hn, rfl⟩

/-- Distance in the angular coordinate from the closed native free interval. -/
def freeIntervalDistance (x : ℝ) : ℝ := max 0 (max (1 - x) (x - 2))

private theorem freeIntervalDistance_nonneg (x : ℝ) : 0 ≤ freeIntervalDistance x := le_max_left _ _

private theorem freeIntervalDistance_le_iff {x d : ℝ} :
    freeIntervalDistance x ≤ d ↔ 0 ≤ d ∧ 1 - d ≤ x ∧ x ≤ 2 + d := by
  simp only [freeIntervalDistance, max_le_iff]
  constructor
  · rintro ⟨h, ha, hb⟩
    exact ⟨h, by linarith, by linarith⟩
  · rintro ⟨h, ha, hb⟩
    exact ⟨h, by linarith, by linarith⟩

/-- Cross-sections keep the actual free-side parameter at depth zero,
then widen symmetrically onto the two paired seams. -/
def collarLocalAngle (s d : I) : ℝ := 1 - d.val / 4 + (1 + d.val / 2) * s.val

private theorem collarLocalAngle_bounds (s d : I) :
    1 - d.val / 4 ≤ collarLocalAngle s d ∧ collarLocalAngle s d ≤ 2 + d.val / 4 := by
  have hc : 0 ≤ 1 + d.val / 2 := by linarith [d.property.1]
  have he := mul_le_mul_of_nonneg_left s.property.2 hc
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg hc s.property.1)
  · unfold collarLocalAngle
    linarith

private theorem collarLocalAngle_bounds_strict (s d : I) (hs0 : 0 < (s : ℝ)) (hs1 : (s : ℝ) < 1) :
    1 - d.val / 4 < collarLocalAngle s d ∧ collarLocalAngle s d < 2 + d.val / 4 := by
  have hc : 0 < 1 + d.val / 2 := by linarith [d.property.1]
  have he := mul_lt_mul_of_pos_left hs1 hc
  constructor
  · exact lt_add_of_pos_right _ (mul_pos hc hs0)
  · unfold collarLocalAngle
    linarith

private theorem collarAngle_bounds (j : Fin 3) (s d : I) :
    0 < (3 * (j.val : ℝ) + collarLocalAngle s d) / 9 ∧
      (3 * (j.val : ℝ) + collarLocalAngle s d) / 9 < 1 := by
  have hj₀ : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
  have hj₁ : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  obtain ⟨l, u⟩ := collarLocalAngle_bounds s d
  have hd := d.property.2
  constructor <;> linarith

def collarAngle (j : Fin 3) (s d : I) : I :=
  ⟨_, (collarAngle_bounds j s d).1.le, (collarAngle_bounds j s d).2.le⟩

theorem collarAngle_pos (j : Fin 3) (s d : I) : 0 < (collarAngle j s d : ℝ) :=
  (collarAngle_bounds j s d).1

theorem collarAngle_lt_one (j : Fin 3) (s d : I) : (collarAngle j s d : ℝ) < 1 :=
  (collarAngle_bounds j s d).2

def collarRadius (s d : I) : I := by
  have h := collarLocalAngle_bounds s d
  have hd : freeIntervalDistance (collarLocalAngle s d) ≤ d.val / 4 :=
    freeIntervalDistance_le_iff.mpr ⟨div_nonneg d.property.1 (by norm_num),h.1,h.2⟩
  refine ⟨1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d), ?_, ?_⟩
  · linarith [d.property.2, freeIntervalDistance_nonneg (collarLocalAngle s d)]
  · linarith

theorem collarRadius_pos (s d : I) : (0 : ℝ) < collarRadius s d := by
  change 0 < 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d)
  linarith [d.property.2, freeIntervalDistance_nonneg (collarLocalAngle s d)]

def collarRawPoint (j : Fin 3) (s d : I) : Disk := diskPolar (collarAngle j s d) (collarRadius s d)

theorem continuous_collarRawPoint (j : Fin 3) : Continuous (fun p : I × I => collarRawPoint j p.1 p.2) := by
  have hLoc : Continuous (fun p : I × I => collarLocalAngle p.1 p.2) := by
    unfold collarLocalAngle
    fun_prop
  have hA : Continuous (fun p : I × I => collarAngle j p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => (3 * (j.val : ℝ) + collarLocalAngle p.1 p.2) / 9)
    exact (continuous_const.add hLoc).div_const _
  have hR : Continuous (fun p : I × I => collarRadius p.1 p.2) := by
    apply Continuous.subtype_mk
    change Continuous (fun p : I × I => 1 - p.2.val / 4 + freeIntervalDistance (collarLocalAngle p.1 p.2))
    unfold freeIntervalDistance
    fun_prop
  exact continuous_diskPolar.comp (hA.prodMk hR)

/-- Inverse depth expressed in the original polar coordinates. -/
def rawCollarHeight (j : Fin 3) (t r : I) : ℝ :=
  4 * (1 - r.val + freeIntervalDistance (9 * t.val - 3 * (j.val : ℝ)))

theorem rawCollarHeight_nonneg (j : Fin 3) (t r : I) : 0 ≤ rawCollarHeight j t r := by
  unfold rawCollarHeight
  linarith [r.property.2, freeIntervalDistance_nonneg (9 * t.val - 3 * (j.val : ℝ))]

theorem continuous_rawCollarHeight (j : Fin 3) : Continuous (fun p : I × I => rawCollarHeight j p.1 p.2) := by
  unfold rawCollarHeight freeIntervalDistance
  fun_prop

theorem rawCollarHeight_collar (j : Fin 3) (s d : I) :
    rawCollarHeight j (collarAngle j s d) (collarRadius s d) = d.val := by
  change 4 * (1 - (1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d)) +
      freeIntervalDistance (9 * ((3 * (j.val : ℝ) + collarLocalAngle s d) / 9) - 3 * (j.val : ℝ))) = d.val
  ring_nf

theorem collarRawPoint_eq (j : Fin 3) {s d t e : I} (h : collarRawPoint j s d = collarRawPoint j t e) :
    s = t ∧ d = e := by
  have hc := diskPolar_eq_coords (collarAngle_pos j s d) (collarAngle_lt_one j s d)
    (collarRadius_pos s d) h
  have hde : d = e := Subtype.ext (by
    rw [← rawCollarHeight_collar j s d, ← rawCollarHeight_collar j t e, hc.1, hc.2])
  subst e
  have he := congrArg Subtype.val hc.1
  change (3 * (j.val : ℝ) + collarLocalAngle s d) / 9 =
    (3 * (j.val : ℝ) + collarLocalAngle t d) / 9 at he
  have he' : (1 + d.val / 2) * s.val = (1 + d.val / 2) * t.val := by
    unfold collarLocalAngle at he
    linarith
  have hd : (1 + d.val / 2 : ℝ) ≠ 0 := by linarith [d.property.1]
  exact ⟨Subtype.ext (mul_left_cancel₀ hd he'),rfl⟩

/-- Any point passing the polar width bound has both inverse coordinates. -/
theorem exists_collar_coords (j : Fin 3) (t r : I) (h : rawCollarHeight j t r ≤ 1) :
    ∃ s d : I, collarAngle j s d = t ∧ collarRadius s d = r ∧ d.val = rawCollarHeight j t r := by
  let x := 9 * t.val - 3 * (j.val : ℝ)
  let d : I := ⟨rawCollarHeight j t r, rawCollarHeight_nonneg j t r, h⟩
  have he : (d : ℝ) / 4 = 1 - r.val + freeIntervalDistance x := by
    change rawCollarHeight j t r / 4 = _
    unfold rawCollarHeight x
    ring
  have hxD : freeIntervalDistance x ≤ d.val / 4 := by linarith [r.property.2]
  obtain ⟨_, hl, hu⟩ := freeIntervalDistance_le_iff.mp hxD
  have hden : 0 < 1 + d.val / 2 := by linarith [d.property.1]
  let s : I := ⟨(x - (1 - d.val / 4)) / (1 + d.val / 2),
    div_nonneg (sub_nonneg.mpr hl) hden.le,
    (div_le_one hden).mpr (by linarith only [hu])⟩
  have hx : collarLocalAngle s d = x := by
    change 1 - d.val / 4 + (1 + d.val / 2) * ((x - (1 - d.val / 4)) / (1 + d.val / 2)) = x
    rw [mul_comm (1 + d.val / 2), div_mul_cancel₀ _ hden.ne']
    ring
  refine ⟨s,d,Subtype.ext ?_,Subtype.ext ?_,rfl⟩
  · change (3 * (j.val : ℝ) + collarLocalAngle s d) / 9 = t.val
    rw [hx]
    unfold x
    ring
  · change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d) = r.val
    rw [hx, he]
    ring

theorem collarRadius_lt_one (s d : I) (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hd0 : d ≠ 0) :
    (collarRadius s d : ℝ) < 1 := by
  have hs0' : 0 < (s : ℝ) := lt_of_le_of_ne s.property.1 (fun h => hs0 (Subtype.ext h.symm))
  have hs1' : (s : ℝ) < 1 := lt_of_le_of_ne s.property.2 (fun h => hs1 (Subtype.ext h))
  have hd' : (0 : ℝ) < d.val := lt_of_le_of_ne d.property.1 (fun h => hd0 (Subtype.ext h.symm))
  obtain ⟨hl,hu⟩ := collarLocalAngle_bounds_strict s d hs0' hs1'
  have hb : freeIntervalDistance (collarLocalAngle s d) < d.val / 4 := by
    unfold freeIntervalDistance
    exact max_lt (by positivity) (max_lt (by linarith only [hl]) (by linarith only [hu]))
  change 1 - d.val / 4 + freeIntervalDistance (collarLocalAngle s d) < 1
  linarith

end WP.Topology.RetainedPantsChart
