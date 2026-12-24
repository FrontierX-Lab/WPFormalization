import Papers.WP.Proof.Topology.Annulus.LoopCircleEmbedding
import Mathlib.Topology.Order.IntermediateValue
import Vendor.SurfaceClassification.LeanEval.ChallengeDeps
import Papers.WP.Proof.Topology.CanonicalOrientableCorners

noncomputable section UnitDiskBoundaryCollapse

/-! A monotone circle reparametrization may collapse selected closed
boundary arcs. Interpolation with the old angle keeps every smaller
concentric circle injective. -/

set_option autoImplicit false

open Set Metric

namespace WP.Topology.StandardOrientable

open WP.Topology.PlanarJordanBridge WP.Topology.SimpleLoopPrimitive

private abbrev Disk := closedBall (0 : ℂ) 1

structure BoundaryCollapse where
  angle : C(unitInterval, unitInterval)
  monotone : Monotone angle
  zero : angle 0 = 0
  one : angle 1 = 1

private def polarDisk (t r : unitInterval) : Disk :=
  ⟨(r.val : ℂ) * (circleParam t.val).val, by
    have hs := mem_sphere_zero_iff_norm.mp (circleParam t.val).property
    rw [mem_closedBall_zero_iff, norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg r.property.1]
    exact r.property.2⟩

private theorem norm_polarDisk (t r : unitInterval) : ‖(polarDisk t r).val‖ = r.val := by
  have hs := mem_sphere_zero_iff_norm.mp (circleParam t.val).property
  simp only [polarDisk, norm_mul, hs, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg r.property.1]

private theorem continuous_polarDisk : Continuous (fun z : unitInterval × unitInterval =>
    polarDisk z.1 z.2) := by
  apply Continuous.subtype_mk
  have h1 : Continuous (fun z : unitInterval × unitInterval => (z.2.val : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)
  have h2 : Continuous (fun z : unitInterval × unitInterval => (circleParam z.1.val).val) :=
    continuous_subtype_val.comp (continuous_circleParam.comp (continuous_subtype_val.comp continuous_fst))
  exact h1.mul h2

private theorem polarDisk_surjective : Function.Surjective
    (fun z : unitInterval × unitInterval => polarDisk z.1 z.2) := by
  intro z
  by_cases hz : z.val = 0
  · exact ⟨(0, 0), Subtype.ext (by simp [polarDisk, hz])⟩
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

private def interpolatedAngle (f : BoundaryCollapse) (r t : unitInterval) : unitInterval :=
  ⟨(1 - r.val) * t.val + r.val * (f.angle t).val, by
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr r.property.2) t.property.1)
        (mul_nonneg r.property.1 (f.angle t).property.1)
    · have h₁ := mul_le_mul_of_nonneg_left t.property.2 (sub_nonneg.mpr r.property.2)
      have h₂ := mul_le_mul_of_nonneg_left (f.angle t).property.2 r.property.1
      linarith⟩

private theorem continuous_interpolatedAngle (f : BoundaryCollapse) :
    Continuous (fun z : unitInterval × unitInterval => interpolatedAngle f z.2 z.1) := by
  apply Continuous.subtype_mk
  have hr : Continuous (fun z : unitInterval × unitInterval => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have ht : Continuous (fun z : unitInterval × unitInterval => z.1.val) :=
    continuous_subtype_val.comp continuous_fst
  have hf : Continuous (fun z : unitInterval × unitInterval => (f.angle z.1).val) :=
    continuous_subtype_val.comp (f.angle.continuous.comp continuous_fst)
  exact ((continuous_const.sub hr).mul ht).add (hr.mul hf)

private theorem interpolatedAngle_zero (f : BoundaryCollapse) (r : unitInterval) :
    interpolatedAngle f r 0 = 0 := Subtype.ext (by simp [interpolatedAngle, f.zero])

private theorem interpolatedAngle_one (f : BoundaryCollapse) (r : unitInterval) :
    interpolatedAngle f r 1 = 1 := Subtype.ext (by simp [interpolatedAngle, f.one])

private theorem interpolatedAngle_boundary (f : BoundaryCollapse) (t : unitInterval) :
    interpolatedAngle f 1 t = f.angle t := Subtype.ext (by simp [interpolatedAngle])

private theorem strictMono_interpolatedAngle (f : BoundaryCollapse)
    {r : unitInterval} (hr : r.val < 1) : StrictMono (interpolatedAngle f r) := by
  intro x y hxy
  change (1 - r.val) * x.val + r.val * (f.angle x).val <
    (1 - r.val) * y.val + r.val * (f.angle y).val
  exact add_lt_add_of_lt_of_le
    (mul_lt_mul_of_pos_left hxy (sub_pos.mpr hr))
    (mul_le_mul_of_nonneg_left (f.monotone hxy.le) r.property.1)

private theorem interpolatedAngle_normalize (f : BoundaryCollapse) (r t : unitInterval) :
    normalizeEndpoint (interpolatedAngle f r t) =
      normalizeEndpoint (interpolatedAngle f r (normalizeEndpoint t)) := by
  by_cases ht : t = 1
  · subst t
    rw [interpolatedAngle_one]
    simp [normalizeEndpoint, interpolatedAngle_zero]
  · simp only [normalizeEndpoint, ht, if_false]

private def interpolatedPolar (f : BoundaryCollapse) (z : unitInterval × unitInterval) : Disk :=
  polarDisk (interpolatedAngle f z.2 z.1) z.2

private theorem interpolatedPolar_respects (f : BoundaryCollapse)
    {x y : unitInterval × unitInterval} (h : polarDisk x.1 x.2 = polarDisk y.1 y.2) :
    interpolatedPolar f x = interpolatedPolar f y := by
  rcases x with ⟨s, r⟩
  rcases y with ⟨t, k⟩
  have hk : r = k := Subtype.ext (by
    simpa only [norm_polarDisk] using congrArg (fun z : Disk => ‖z.val‖) h)
  subst k
  by_cases hr : r.val = 0
  · apply Subtype.ext
    simp [interpolatedPolar, polarDisk, hr]
  · have hs : circleParam s.val = circleParam t.val := by
      apply Subtype.ext
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr)
      exact congrArg Subtype.val h
    have hst := (circleParam_eq_normalize_iff s t).mp hs
    have ht : circleParam (interpolatedAngle f r s).val =
        circleParam (interpolatedAngle f r t).val := by
      apply (circleParam_eq_normalize_iff _ _).mpr
      rw [interpolatedAngle_normalize f r s, interpolatedAngle_normalize f r t, hst]
    exact Subtype.ext (congrArg (fun z : sphere (0 : ℂ) 1 => (r.val : ℂ) * z.val) ht)

/-- Continuous extension of the prescribed boundary collapse to the
literal closed disk, by interpolation of its original angle. -/
def BoundaryCollapse.diskMap (f : BoundaryCollapse) (z : Disk) : Disk :=
  interpolatedPolar f (Function.surjInv polarDisk_surjective z)

private theorem BoundaryCollapse.diskMap_polar (f : BoundaryCollapse) (t r : unitInterval) :
    f.diskMap (polarDisk t r) = interpolatedPolar f (t, r) := by
  apply interpolatedPolar_respects
  exact Function.rightInverse_surjInv polarDisk_surjective (polarDisk t r)

theorem BoundaryCollapse.continuous_diskMap (f : BoundaryCollapse) : Continuous f.diskMap := by
  have hq := continuous_polarDisk.isClosedMap.isQuotientMap continuous_polarDisk polarDisk_surjective
  apply hq.continuous_iff.mpr
  have he : f.diskMap ∘ (fun z : unitInterval × unitInterval => polarDisk z.1 z.2) =
      interpolatedPolar f := funext fun z => f.diskMap_polar z.1 z.2
  rw [he]
  exact continuous_polarDisk.comp (continuous_interpolatedAngle f |>.prodMk continuous_snd)

theorem BoundaryCollapse.diskMap_boundary (f : BoundaryCollapse) (t : unitInterval) :
    f.diskMap (polarDisk t 1) = polarDisk (f.angle t) 1 := by
  rw [f.diskMap_polar, interpolatedPolar, interpolatedAngle_boundary]

private theorem polarDisk_unit_boundary (t : unitInterval) :
    polarDisk t 1 = Complex.ClosedUnitDisc.bdyPtOfReal t.val := by
  apply Subtype.ext
  change (1 : ℂ) * (AddCircle.toCircle (t.val : AddCircle (1 : ℝ))).val =
    (Complex.ClosedUnitDisc.bdyPtOfReal t.val).val
  rw [one_mul, AddCircle.toCircle_apply_mk, div_one]
  rfl

/-- The angular description is in the original vendored boundary
coordinates used by the canonical surface relation. -/
theorem BoundaryCollapse.diskMap_bdyPtOfReal (f : BoundaryCollapse) (t : unitInterval) :
    f.diskMap (Complex.ClosedUnitDisc.bdyPtOfReal t.val) =
      Complex.ClosedUnitDisc.bdyPtOfReal (f.angle t).val := by
  rw [← polarDisk_unit_boundary t, f.diskMap_boundary, polarDisk_unit_boundary]

theorem BoundaryCollapse.norm_diskMap (f : BoundaryCollapse) (z : Disk) :
    ‖(f.diskMap z).val‖ = ‖z.val‖ := by
  obtain ⟨⟨t, r⟩, rfl⟩ := polarDisk_surjective z
  simp only [f.diskMap_polar, interpolatedPolar, norm_polarDisk]

theorem BoundaryCollapse.diskMap_surjective (f : BoundaryCollapse) :
    Function.Surjective f.diskMap := by
  intro z
  obtain ⟨⟨t, r⟩, rfl⟩ := polarDisk_surjective z
  letI : PreconnectedSpace unitInterval := Subtype.preconnectedSpace isPreconnected_Icc
  have hc : Continuous (interpolatedAngle f r) := (continuous_interpolatedAngle f).comp
    (continuous_id.prodMk continuous_const)
  have ht : t ∈ Icc (interpolatedAngle f r 0) (interpolatedAngle f r 1) := by
    rw [interpolatedAngle_zero, interpolatedAngle_one]
    exact ⟨t.property.1, t.property.2⟩
  obtain ⟨s, hs⟩ := intermediate_value_univ 0 1 hc ht
  exact ⟨polarDisk s r, by rw [f.diskMap_polar, interpolatedPolar, hs]⟩

private theorem interpolatedAngle_circle_injective (f : BoundaryCollapse)
    {r : unitInterval} (hr : r.val < 1) {s t : unitInterval}
    (h : circleParam (interpolatedAngle f r s).val =
      circleParam (interpolatedAngle f r t).val) :
    circleParam s.val = circleParam t.val := by
  have hinj := (strictMono_interpolatedAngle f hr).injective
  have hn (u : unitInterval) : interpolatedAngle f r (normalizeEndpoint u) ≠ 1 := by
    intro hu
    apply (normalizeEndpoint_mem u).2.ne
    apply hinj
    exact hu.trans (interpolatedAngle_one f r).symm
  have he := (circleParam_eq_normalize_iff _ _).mp h
  rw [interpolatedAngle_normalize f r s, interpolatedAngle_normalize f r t] at he
  have hs' : normalizeEndpoint (interpolatedAngle f r (normalizeEndpoint s)) =
      interpolatedAngle f r (normalizeEndpoint s) := if_neg (hn s)
  have ht' : normalizeEndpoint (interpolatedAngle f r (normalizeEndpoint t)) =
      interpolatedAngle f r (normalizeEndpoint t) := if_neg (hn t)
  rw [hs', ht'] at he
  exact (circleParam_eq_normalize_iff s t).mpr (hinj he)

/-- The collapse is injective at every point strictly inside the literal
disk. The norm formula prevents identification with the old boundary. -/
theorem BoundaryCollapse.diskMap_injOn_interior (f : BoundaryCollapse) :
    InjOn f.diskMap {z : Disk | ‖z.val‖ < 1} := by
  intro x hx y _ h
  obtain ⟨⟨s, r⟩, rfl⟩ := polarDisk_surjective x
  obtain ⟨⟨t, k⟩, rfl⟩ := polarDisk_surjective y
  rw [f.diskMap_polar, f.diskMap_polar] at h
  have hk : r = k := Subtype.ext (by
    simpa only [interpolatedPolar, norm_polarDisk] using congrArg (fun z : Disk => ‖z.val‖) h)
  subst k
  by_cases hr0 : r.val = 0
  · apply Subtype.ext
    simp [polarDisk, hr0]
  · have hr : r.val < 1 := by
      simpa only [mem_setOf_eq, norm_polarDisk] using hx
    have he : circleParam (interpolatedAngle f r s).val =
        circleParam (interpolatedAngle f r t).val := by
      apply Subtype.ext
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr0)
      exact congrArg Subtype.val h
    have ht := interpolatedAngle_circle_injective f hr he
    exact Subtype.ext (congrArg (fun z : sphere (0 : ℂ) 1 => (r.val : ℂ) * z.val) ht)

end WP.Topology.StandardOrientable

end UnitDiskBoundaryCollapse

noncomputable section NativePlanarBoundaryAngle

/-! Collapse precisely the actual free sides in the standard genus-zero
word. In each three-side block both paired sides keep their original
interval parameter and the middle free side becomes one endpoint. -/

set_option autoImplicit false

namespace WP.Topology.StandardOrientable

private def clip (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem clip_nonneg (x : ℝ) : 0 ≤ clip x :=
  le_min zero_le_one (le_max_left _ _)

private theorem clip_le_one (x : ℝ) : clip x ≤ 1 := min_le_left _ _

private theorem clip_of_nonpos {x : ℝ} (hx : x ≤ 0) : clip x = 0 := by
  rw [clip, max_eq_left hx, min_eq_right zero_le_one]

private theorem clip_of_one_le {x : ℝ} (hx : 1 ≤ x) : clip x = 1 := by
  exact min_eq_left (hx.trans (le_max_right _ _))

private theorem clip_of_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clip x = x := by
  rw [clip, max_eq_right h₀, min_eq_right h₁]

private theorem continuous_clip : Continuous clip :=
  continuous_const.min (continuous_const.max continuous_id)

private theorem monotone_clip : Monotone clip :=
  fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)

private def retainedAngle (b : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range b, (clip (x - 3 * (j : ℝ)) + clip (x - (3 * (j : ℝ) + 2)))

private theorem continuous_retainedAngle (b : ℕ) : Continuous (retainedAngle b) := by
  apply continuous_finset_sum
  intro j _
  exact (continuous_clip.comp (continuous_id.sub continuous_const)).add
    (continuous_clip.comp (continuous_id.sub continuous_const))

private theorem monotone_retainedAngle (b : ℕ) : Monotone (retainedAngle b) := by
  intro x y h
  apply Finset.sum_le_sum
  intro j _
  exact add_le_add (monotone_clip (sub_le_sub_right h _)) (monotone_clip (sub_le_sub_right h _))

private theorem retainedAngle_nonneg (b : ℕ) (x : ℝ) : 0 ≤ retainedAngle b x :=
  Finset.sum_nonneg fun j _ => add_nonneg (clip_nonneg _) (clip_nonneg _)

private theorem retainedAngle_le (b : ℕ) (x : ℝ) : retainedAngle b x ≤ 2 * (b : ℝ) := by
  calc
    _ ≤ ∑ _ ∈ Finset.range b, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      linarith [clip_le_one (x - 3 * (j : ℝ)), clip_le_one (x - (3 * (j : ℝ) + 2))]
    _ = _ := by simp [mul_comm]

private theorem retainedAngle_zero (b : ℕ) : retainedAngle b 0 = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
  rw [clip_of_nonpos (by linarith), clip_of_nonpos (by linarith), add_zero]

private theorem retainedAngle_above (b : ℕ) {x : ℝ} (hx : 3 * (b : ℝ) ≤ x) :
    retainedAngle b x = 2 * (b : ℝ) := by
  calc
    _ = ∑ _j ∈ Finset.range b, (2 : ℝ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ (b : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      rw [clip_of_one_le (by linarith), clip_of_one_le (by linarith)]
      norm_num
    _ = _ := by simp [mul_comm]

private def slotContribution (k : Fin 3) (t : ℝ) : ℝ :=
  if k = 0 then t else if k = 1 then 1 else 1 + t

private theorem retainedAngle_block (b j : ℕ) (hj : j < b) (k : Fin 3)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    retainedAngle b (3 * (j : ℝ) + (k.val : ℝ) + t) =
      2 * (j : ℝ) + slotContribution k t := by
  induction b with
  | zero => omega
  | succ b ih =>
    let x := 3 * (j : ℝ) + (k.val : ℝ) + t
    change retainedAngle (b+1) x = _
    rw [retainedAngle, Finset.sum_range_succ]
    change retainedAngle b x + (clip (x - 3 * (b : ℝ)) + clip (x - (3 * (b : ℝ) + 2))) = _
    by_cases h : j < b
    · have hb : (j : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
      have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
      rw [clip_of_nonpos (by dsimp [x]; linarith [ht.2]),
        clip_of_nonpos (by dsimp [x]; linarith [ht.2]), add_zero, add_zero]
      exact ih h
    · have heq : j = b := by omega
      subst j
      have hx : 3 * (b : ℝ) ≤ x := by
        dsimp [x]
        linarith [ht.1, Nat.cast_nonneg (α := ℝ) k.val]
      rw [retainedAngle_above b hx]
      have hfirst : x - 3 * (b : ℝ) = (k.val : ℝ) + t := by dsimp [x]; ring
      have hsecond : x - (3 * (b : ℝ) + 2) = (k.val : ℝ) + t - 2 := by dsimp [x]; ring
      rw [hfirst, hsecond]
      fin_cases k
      · norm_num [slotContribution]
        rw [clip_of_unit ht.1 ht.2, clip_of_nonpos (by linarith [ht.2]), add_zero]
      · norm_num [slotContribution]
        rw [clip_of_one_le (by linarith [ht.1]), clip_of_nonpos (by linarith [ht.2]), add_zero]
      · norm_num [slotContribution]
        rw [clip_of_one_le (by linarith [ht.1]), clip_of_unit (by linarith [ht.1]) (by linarith [ht.2])]

/-- The original equally timed genus-zero boundary, with precisely the
middle free interval of each block suppressed. -/
def planarFreeSideCollapse (b : ℕ) (hb : 0 < b) : BoundaryCollapse := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hd : 0 < 2 * (b : ℝ) := by positivity
  refine {
    angle := ⟨fun t => ⟨retainedAngle b (3 * (b : ℝ) * t.val) / (2 * (b : ℝ)),
      div_nonneg (retainedAngle_nonneg _ _) hd.le,
      (div_le_one hd).mpr (retainedAngle_le _ _)⟩, ?_⟩
    monotone := ?_
    zero := ?_
    one := ?_ }
  · apply Continuous.subtype_mk
    exact ((continuous_retainedAngle _).comp
      (continuous_const.mul continuous_subtype_val)).div_const _
  · intro s t hst
    apply div_le_div_of_nonneg_right _ hd.le
    exact monotone_retainedAngle b (mul_le_mul_of_nonneg_left hst (by positivity))
  · apply Subtype.ext
    simp [retainedAngle_zero]
  · apply Subtype.ext
    change retainedAngle b (3 * (b : ℝ) * 1) / (2 * (b : ℝ)) = 1
    rw [mul_one, retainedAngle_above b le_rfl, div_self hd.ne']

/-- The point with the given interval parameter on one of the three
original sides of handle-free block j. -/
def planarBoundaryBlockParameter (b : ℕ) (hb : 0 < b)
    (j : Fin b) (k : Fin 3) (t : unitInterval) : unitInterval := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hd : 0 < 3 * (b : ℝ) := by positivity
  have hj : (j.val : ℝ) + 1 ≤ b := by exact_mod_cast Nat.succ_le_of_lt j.isLt
  have hk : (k.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  refine ⟨(3 * (j.val : ℝ) + (k.val : ℝ) + t.val) / (3 * (b : ℝ)),
    div_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) j.val,
      Nat.cast_nonneg (α := ℝ) k.val, t.property.1]) hd.le, (div_le_one hd).mpr ?_⟩
  linarith [t.property.2]

/-- Both retained sides preserve their complete unit-interval
parameters. The free side of the actual original block is constant. -/
theorem planarFreeSideCollapse_block (b : ℕ) (hb : 0 < b)
    (j : Fin b) (k : Fin 3) (t : unitInterval) :
    ((planarFreeSideCollapse b hb).angle (planarBoundaryBlockParameter b hb j k t)).val =
      (2 * (j.val : ℝ) + (if k = 0 then t.val else if k = 1 then 1 else 1 + t.val)) /
        (2 * (b : ℝ)) := by
  have hbR : 0 < (b : ℝ) := Nat.cast_pos.mpr hb
  have hd : 3 * (b : ℝ) ≠ 0 := by positivity
  change retainedAngle b
      (3 * (b : ℝ) * ((3 * (j.val : ℝ) + (k.val : ℝ) + t.val) / (3 * (b : ℝ)))) /
        (2 * (b : ℝ)) = _
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd,
    retainedAngle_block b j.val j.isLt k t.property] <;> rfl

end WP.Topology.StandardOrientable

end NativePlanarBoundaryAngle
