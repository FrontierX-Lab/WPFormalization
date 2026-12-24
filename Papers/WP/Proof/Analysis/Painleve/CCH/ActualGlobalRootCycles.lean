import Papers.WP.Proof.Analysis.Painleve.CCH.ActualSchwarzMiddleBoundaryArc

/-! The actual global two-bank cycles on the original cubic. The fixed old
contours retain their original local domain; no total function is changed. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveGlobalPeriods
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle
open scoped Topology

def globalOriginalJ (s : ℂ) : ℂ := rootSegmentPeriod s
def globalOriginalHat (s : ℂ) : ℂ := hatSegmentPeriod s

def globalCycleScale (hat : Bool) (s : ℂ) : ℂ :=
  if hat then hatSegmentScale s else segmentScale s
def globalCycleCoordinate (hat : Bool) (bank : Fin 2) (s : ℂ) (t : ℝ) : ℂ :=
  if hat then hatSegmentPoint s (if bank = 0 then 1 - t else t)
  else rootSegmentPoint s (if bank = 0 then t else 1 - t)
def globalCycleRoot (hat : Bool) (bank : Fin 2) (s : ℂ) (t : ℝ) : ℂ :=
  if hat then
    if bank = 0 then hatSegmentRoot s (1 - t) else -hatSegmentRoot s t
  else if bank = 0 then -rootSegmentRoot s t else rootSegmentRoot s (1 - t)
def globalCycleVelocity (hat : Bool) (bank : Fin 2) (s : ℂ) : ℂ :=
  if bank = 0 then -globalCycleScale hat s else globalCycleScale hat s
def globalCycleLift (hat : Bool) (bank : Fin 2) (s : ℂ) (t : ℝ) : ℂ × ℂ :=
  (globalCycleCoordinate hat bank s t, ((Real.sqrt 3 : ℝ) : ℂ) * globalCycleRoot hat bank s t)
def globalCycleRdu (hat : Bool) (s : ℂ) : ℂ :=
  ∑ bank : Fin 2, ∫ t : ℝ in (0 : ℝ)..1,
    globalCycleRoot hat bank s t * globalCycleVelocity hat bank s

lemma globalRoot31_endpoints (s : ℂ) : rootSegmentRoot s 0 = 0 ∧ rootSegmentRoot s 1 = 0 := by
  simp [rootSegmentRoot, segmentWeight]
lemma globalRoot23_endpoints (s : ℂ) : hatSegmentRoot s 0 = 0 ∧ hatSegmentRoot s 1 = 0 := by
  simp [hatSegmentRoot, segmentWeight]

lemma globalCycle_square {s : ℂ} (hs : 0 < s.im) (hat : Bool) (bank : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    globalCycleRoot hat bank s t ^ 2 = nativeCubic (globalCycleCoordinate hat bank s t) s := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases hat <;> fin_cases bank
  · simpa [globalCycleRoot, globalCycleCoordinate] using rootSegmentRoot_square hs ht
  · simpa [globalCycleRoot, globalCycleCoordinate] using rootSegmentRoot_square hs ht'
  · simpa [globalCycleRoot, globalCycleCoordinate] using hatSegmentRoot_square hs ht'
  · simpa [globalCycleRoot, globalCycleCoordinate] using hatSegmentRoot_square hs ht

theorem globalCycle_equation {s : ℂ} (hs : 0 < s.im) (hat : Bool) (bank : Fin 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (nativeWeierstrass s).toAffine.Equation (globalCycleLift hat bank s t).1
      (globalCycleLift hat bank s t).2 :=
  (nativeWeierstrass_equation_iff _ _ _).mpr (globalCycle_square hs hat bank ht)

lemma globalCycleCoordinate_continuous (hat : Bool) (bank : Fin 2) (s : ℂ) :
    Continuous (globalCycleCoordinate hat bank s) := by
  change Continuous (fun t : ℝ => globalCycleCoordinate hat bank s t)
  cases hat <;> fin_cases bank <;>
    norm_num [globalCycleCoordinate, hatSegmentPoint, rootSegmentPoint] <;> fun_prop

lemma globalCycleRoot_continuousOn {s : ℂ} (hs : 0 < s.im) (hat : Bool) (bank : Fin 2) :
    ContinuousOn (globalCycleRoot hat bank s) (Icc (0 : ℝ) 1) := by
  have h31 := rootSegmentRoot_continuous hs
  have h23 := hatSegmentRoot_continuousOn hs
  have hflip : Continuous (fun t : ℝ => 1 - t) := by fun_prop
  have hflipmem : MapsTo (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  cases hat <;> fin_cases bank
  · exact h31.neg.continuousOn
  · exact (h31.comp hflip).continuousOn
  · exact h23.comp hflip.continuousOn hflipmem
  · exact h23.neg

/-- This is an actual continuous two-piece lift on the original Weierstrass
curve. The endpoints have R=0; they are not asserted ordinary u-chart points. -/
theorem globalCycleLift_continuousOn {s : ℂ} (hs : 0 < s.im) (hat : Bool) (bank : Fin 2) :
    ContinuousOn (globalCycleLift hat bank s) (Icc (0 : ℝ) 1) :=
  (globalCycleCoordinate_continuous hat bank s).continuousOn.prodMk
    ((globalCycleRoot_continuousOn hs hat bank).const_mul _)

theorem globalCycleLift_joins (hat : Bool) (s : ℂ) :
    globalCycleLift hat 0 s 1 = globalCycleLift hat 1 s 0 ∧
      globalCycleLift hat 1 s 1 = globalCycleLift hat 0 s 0 := by
  cases hat <;> simp [globalCycleLift, globalCycleCoordinate, globalCycleRoot,
    rootSegmentPoint, hatSegmentPoint, segmentScale, hatSegmentScale,
    globalRoot31_endpoints, globalRoot23_endpoints]

lemma globalCycleCoordinate_hasDerivAt (hat : Bool) (bank : Fin 2) (s : ℂ) (t : ℝ) :
    HasDerivAt (globalCycleCoordinate hat bank s) (globalCycleVelocity hat bank s) t := by
  have h31 (t : ℝ) : HasDerivAt (rootSegmentPoint s) (-segmentScale s) t := by
    have hh := (hasDerivAt_const t (nativeRoot3 s)).sub
      (((hasDerivAt_id t).ofReal_comp).const_mul (segmentScale s))
    convert hh using 1
    · rfl
    · simp
  have h23 (t : ℝ) : HasDerivAt (hatSegmentPoint s) (hatSegmentScale s) t := by
    have hh := (((hasDerivAt_id t).ofReal_comp).const_mul (hatSegmentScale s)).const_add
      (nativeRoot2 s)
    convert hh using 1
    · rfl
    · simp
  have hf : HasDerivAt (fun t : ℝ => 1 - t) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub 1
  cases hat <;> fin_cases bank
  · exact h31 t
  · convert (h31 (1 - t)).scomp t hf using 1
    · rfl
    · simp [globalCycleVelocity, globalCycleScale]
  · convert (h23 (1 - t)).scomp t hf using 1
    · rfl
    · simp [globalCycleVelocity, globalCycleScale]
  · exact h23 t

lemma globalCycle_integrable {s : ℂ} (hs : 0 < s.im) (hat : Bool) (bank : Fin 2) :
    IntervalIntegrable (fun t => globalCycleRoot hat bank s t * globalCycleVelocity hat bank s)
      volume 0 1 :=
  ((globalCycleRoot_continuousOn hs hat bank).mul continuousOn_const).intervalIntegrable_of_Icc
    (by norm_num)

theorem globalCycleRdu_eq (hat : Bool) (s : ℂ) :
    globalCycleRdu hat s = if hat then globalOriginalHat s else globalOriginalJ s := by
  cases hat
  · norm_num [globalCycleRdu, Fin.sum_univ_two, globalCycleRoot,
      globalCycleVelocity, globalCycleScale]
    rw [globalOriginalJ, rootSegmentPeriod_eq_integralRoot]
    ring
  · norm_num [globalCycleRdu, Fin.sum_univ_two, globalCycleRoot,
      globalCycleVelocity, globalCycleScale]
    rw [globalOriginalHat, hatSegmentPeriod]
    ring

theorem globalOriginal_pair_eq_local {s : ℂ} (hs : s ∈ note9FullDomain) :
    globalOriginalJ s = positiveNote9Period s ∧ globalOriginalHat s = actualHatPeriod s :=
  ⟨(originalJ_eq_rootSegment hs).symm, (actualHatPeriod_eq_hatSegment hs).symm⟩

/-- The same actual global pair has genuine triangle addition on all H. -/
theorem globalOriginalHat_reflection {s : ℂ} (hs : 0 < s.im) :
    globalOriginalHat s - globalOriginalJ s =
      -I * star (globalOriginalHat (periodReflection s)) := by
  have hΦ : 0 < (periodReflection s).im := by rwa [periodReflection_im]
  have hh := triangle_period_zero hs
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
  simp only [Fin.sum_univ_zero, add_zero] at hh
  change (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 0 t) * triangleVelocity s 0) +
    ((∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1) +
     (∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2)) = 0 at hh
  have hfirst := triangle_first_reflected_period hΦ
  rw [periodReflection_involution] at hfirst
  rw [hfirst, triangle_second_period hs, triangle_third_period hs] at hh
  change hatSegmentPeriod s - rootSegmentPeriod s =
    -I * star (hatSegmentPeriod (periodReflection s))
  linear_combination -(2 : ℂ) * hh

theorem globalCycle_fiber_elliptic {s : ℂ} (hs : 0 < s.im) :
    (nativeWeierstrass s).IsElliptic := by
  apply (nativeWeierstrass_elliptic_iff s).mpr
  constructor
  · intro he
    simp [he] at hs
  · intro he
    simp [he] at hs

end WP.Analysis.PainleveGlobalPeriods
