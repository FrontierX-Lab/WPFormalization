import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalSchwarzUnivalence

/-! The original adjacent root integral with direction r2 to r1.  The closed
upper disk uses the unique incoming continuation, not raw Cardano cut values. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveAdjacentPeriod
open Complex Set Filter Metric MeasureTheory
open PainleveCardano PainleveNativeElliptic PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveGlobalPeriods PainleveUnboundedSchwarz
open PainleveGlobalUnivalence PainleveNote9FullDomain
open WP.Topology.JordanDisk
open scoped _root_.Topology

def adjacentCoordinate (s : ℂ) (t : ℝ) : ℂ := triangleCoordinate s 0 (1 - t)
def adjacentRoot (s : ℂ) (t : ℝ) : ℂ := triangleSheet s (adjacentCoordinate s t)
def adjacentVelocity (s : ℂ) : ℂ := -triangleVelocity s 0
def adjacentLift (s : ℂ) (t : ℝ) : ℂ × ℂ := (adjacentCoordinate s t, adjacentRoot s t)

/-- This is the actual single segment integral, not a complete two-bank period. -/
def actualAdjacentPeriod (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, adjacentRoot s t * adjacentVelocity s

theorem adjacentCoordinate_endpoints (s : ℂ) :
    adjacentCoordinate s 0 = nativeRoot2 s ∧ adjacentCoordinate s 1 = nativeRoot1 s := by
  norm_num [adjacentCoordinate, triangleCoordinate, triangleVertex]

theorem adjacentCoordinate_hasDerivAt (s : ℂ) (t : ℝ) :
    HasDerivAt (adjacentCoordinate s) (adjacentVelocity s) t := by
  convert (triangleCoordinate_hasDerivAt s 0 (1 - t)).scomp t
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)) using 1
  · rfl
  · simp [adjacentVelocity]

theorem adjacentRoot_square {s : ℂ} (hs : 0 < s.im) {t : ℝ}
    (_ht : t ∈ Icc (0 : ℝ) 1) :
    (adjacentLift s t).2 ^ 2 = nativeCubic (adjacentLift s t).1 s := by
  exact triangleSheet_square hs _

theorem adjacentLift_continuousOn {s : ℂ} (hs : 0 < s.im) :
    ContinuousOn (adjacentLift s) (Icc (0 : ℝ) 1) := by
  have hu : Continuous (adjacentCoordinate s) := by
    unfold adjacentCoordinate triangleCoordinate
    fun_prop
  apply hu.continuousOn.prodMk
  intro t ht
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact (show ContinuousAt (triangleSheet s) (adjacentCoordinate s t) from
    triangleSheet_continuousAt (triangleCoordinate_bounds hs 0 ht')).comp_continuousWithinAt
      hu.continuousWithinAt

theorem adjacentRoot_endpoints (s : ℂ) : adjacentRoot s 0 = 0 ∧ adjacentRoot s 1 = 0 := by
  simp only [adjacentRoot, (adjacentCoordinate_endpoints s).1, (adjacentCoordinate_endpoints s).2]
  simp [triangleSheet]

lemma actualAdjacentPeriod_reverse (s : ℂ) :
    actualAdjacentPeriod s = -(∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 0 t) * triangleVelocity s 0) := by
  have he := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => triangleSheet s (triangleCoordinate s 0 t) * triangleVelocity s 0)
    (a := (0 : ℝ)) (b := 1) 1
  simp only [actualAdjacentPeriod, adjacentRoot, adjacentCoordinate, adjacentVelocity,
    mul_neg, intervalIntegral.integral_neg]
  congr 1
  simpa only [sub_self, sub_zero] using he

/-- The factor and sign come from the actual calibrated triangle and reversal. -/
theorem actualAdjacentPeriod_twice {s : ℂ} (hs : 0 < s.im) :
    2 * actualAdjacentPeriod s = globalOriginalJ s - globalOriginalHat s := by
  have hh := triangle_period_zero hs
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ] at hh
  simp only [Fin.sum_univ_zero, add_zero] at hh
  change (∫ t : ℝ in (0 : ℝ)..1,
    triangleSheet s (triangleCoordinate s 0 t) * triangleVelocity s 0) +
    ((∫ t : ℝ in (0 : ℝ)..1,
      triangleSheet s (triangleCoordinate s 1 t) * triangleVelocity s 1) +
      (∫ t : ℝ in (0 : ℝ)..1,
        triangleSheet s (triangleCoordinate s 2 t) * triangleVelocity s 2)) = 0 at hh
  rw [triangle_second_period hs, triangle_third_period hs] at hh
  rw [actualAdjacentPeriod_reverse]
  unfold globalOriginalJ globalOriginalHat
  linear_combination -(2 : ℂ) * hh

/-- The upper continuation is specified only on the original closed disk. -/
def actualAdjacentClosed (s : ℂ) : ℂ :=
  if h : 0 ≤ s.im then positiveNote9Period s * (1 - closedUpperSchwarz ⟨s, h⟩) / 2 else 0

lemma actualAdjacentClosed_formula {s : ℂ} (hs : 0 ≤ s.im) :
    actualAdjacentClosed s = positiveNote9Period s * (1 - closedUpperSchwarz ⟨s, hs⟩) / 2 := by
  simp only [actualAdjacentClosed, dite_eq_left hs]

theorem actualAdjacentClosed_continuousOn :
    ContinuousOn actualAdjacentClosed originalClosedDomain := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let f : originalClosedDomain → ClosedUpperHalfPlane := fun s => ⟨s, s.property.1⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have hc : Continuous (fun s : originalClosedDomain =>
      positiveNote9Period s * (1 - closedUpperSchwarz (f s)) / 2) :=
    (originalJ_continuousOn_closed.domRestrict.mul
      (continuous_const.sub (closedUpperSchwarz_continuous.comp hf))).div_const _
  convert hc using 1
  funext s
  exact actualAdjacentClosed_formula s.property.1

/-- Whole-Omega identification extends to the outer circle by genuine continuity. -/
theorem globalOriginalJ_eq_literal_closed {s : ℂ} (hs : s ∈ originalClosedDomain)
    (hp : 0 < s.im) : globalOriginalJ s = positiveNote9Period s := by
  have hcl : s ∈ closure note9FullDomain := by rwa [originalClosedDomain_closure]
  have : NeBot (𝓝[note9FullDomain] s) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hglobal : Tendsto globalOriginalJ (𝓝[note9FullDomain] s)
      (𝓝 (globalOriginalJ s)) := (globalOriginalJ_analytic s hp).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds
  have hliteral := ((originalJ_continuousOn_closed s hs).mono originalOpen_subset_closed).tendsto
  apply tendsto_nhds_unique hglobal
  apply hliteral.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (globalOriginal_pair_eq_local hq).1.symm

theorem actualAdjacentClosed_eq_integral {s : ℂ} (hs : s ∈ originalClosedDomain)
    (hp : 0 < s.im) : actualAdjacentClosed s = actualAdjacentPeriod s := by
  rw [actualAdjacentClosed_formula hs.1, closedUpperSchwarz_interior _ hp,
    ← globalOriginalJ_eq_literal_closed hs hp, globalOriginalSchwarz]
  have hn := globalOriginalJ_ne_zero hp
  have hh := actualAdjacentPeriod_twice hp
  field_simp [hn]
  linear_combination -hh

theorem actualAdjacentClosed_incoming {s : ℂ} (hs : s ∈ originalClosedDomain) :
    Tendsto actualAdjacentPeriod (𝓝[note9FullDomain] s) (𝓝 (actualAdjacentClosed s)) := by
  apply (((actualAdjacentClosed_continuousOn s hs).mono originalOpen_subset_closed).tendsto).congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact actualAdjacentClosed_eq_integral (originalOpen_subset_closed hq) hq.1

theorem actualAdjacentClosed_incoming_neBot {s : ℂ} (hs : s ∈ originalClosedDomain) :
    NeBot (𝓝[note9FullDomain] s) := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rwa [originalClosedDomain_closure]

theorem actualAdjacentClosed_unique {g : ℂ → ℂ} (hg : ContinuousOn g originalClosedDomain)
    (he : EqOn g actualAdjacentPeriod note9FullDomain) :
    EqOn g actualAdjacentClosed originalClosedDomain := by
  intro s hs
  have : NeBot (𝓝[note9FullDomain] s) := actualAdjacentClosed_incoming_neBot hs
  apply tendsto_nhds_unique _ (actualAdjacentClosed_incoming hs)
  apply ((hg s hs).mono originalOpen_subset_closed).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact he hq

theorem actualAdjacentClosed_real (x : ℝ) :
    actualAdjacentClosed (x : ℂ) =
      positiveNote9Period (x : ℂ) * (1 - realSchwarzBoundary x) / 2 := by
  rw [actualAdjacentClosed_formula (by simp), closedUpperSchwarz_real]

theorem actualAdjacentPeriod_real_incoming {x : ℝ} (hx : |x| ≤ 21 / 4) :
    Tendsto actualAdjacentPeriod (𝓝[note9FullDomain] (x : ℂ))
      (𝓝 (positiveNote9Period (x : ℂ) * (1 - realSchwarzBoundary x) / 2)) := by
  rw [← actualAdjacentClosed_real]
  exact actualAdjacentClosed_incoming ⟨by simp, by simpa using hx⟩

end WP.Analysis.PainleveAdjacentPeriod
