import Papers.WP.Proof.Local.FullWindowGroups.WindowBorel
import Papers.WP.Proof.Local.CyclicTupleUnfolding.ParabolicIndex
import Papers.WP.Proof.Local.CoreEndsDictionary.Parabolic
import Papers.WP.Proof.Geometry.ActualCuspOccupationEvent

/-! The rooted parabolic event in (20.5) is Borel for the actual Chabauty
topology. Compact SL matrix windows avoid an arbitrary choice of PSL lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.Local.BallBorel

open Set Metric _root_.Topology TopologicalSpace WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.FN WP.V5.Stage1.CyclicUnfold WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open MeasureTheory
open scoped UpperHalfPlane MatrixGroups

/-- This is the event that the root has a parabolic mover inside its
strict displacement window. The lower bound excludes the identity. -/
def shortParabolicRootEvent (R : ℝ) : Set SubgroupState :=
  {G | ∃ a ∈ G.group, IsParabolicPSL a ∧ 0 < dist UpperHalfPlane.I (a • UpperHalfPlane.I) ∧
      dist UpperHalfPlane.I (a • UpperHalfPlane.I) < R}

/-- The individual parabolics seen by the strict rooted window. -/
def shortParabolicMovers (R : ℝ) : Set PSL2 :=
  {a | IsParabolicPSL a ∧ 0 < dist UpperHalfPlane.I (a • UpperHalfPlane.I) ∧
    dist UpperHalfPlane.I (a • UpperHalfPlane.I) < R}

/-- The actual local event is a countable union of hit-compact events,
using two rational bounds on positive displacement. -/
private theorem shortParabolic_measurable_events (R : ℝ) :
    MeasurableSet (shortParabolicMovers R) ∧ MeasurableSet (shortParabolicRootEvent R) := by
  let J := {q : ℚ × ℚ // 0 < (q.1 : ℝ) ∧ (q.2 : ℝ) < R}
  let D (a : SL(2, ℝ)) := dist UpperHalfPlane.I (a • UpperHalfPlane.I)
  let L (j : J) := {a : SL(2, ℝ) |
    (j.val.1 : ℝ) ≤ D a ∧ D a ≤ (j.val.2 : ℝ) ∧ |Matrix.trace a.val| = 2}
  let K (j : J) := (QuotientGroup.mk : SL(2, ℝ) → PSL2) '' L j
  have hDc : Continuous D := continuous_const.dist (continuous_id.smul continuous_const)
  have hTrace : Continuous (fun a : SL(2, ℝ) => |Matrix.trace a.val|) := by
    unfold Matrix.trace
    fun_prop
  have hL (j : J) : IsCompact (L j) := by
    have hB : IsCompact ((fun a : SL(2, ℝ) => a • UpperHalfPlane.I) ⁻¹'
        Metric.closedBall UpperHalfPlane.I (j.val.2 : ℝ)) :=
      UpperHalfPlane.isProperMap_smul_I.isCompact_preimage (isCompact_closedBall _ _)
    have hClosed : IsClosed {a : SL(2, ℝ) |
      (j.val.1 : ℝ) ≤ D a ∧ |Matrix.trace a.val| = 2} :=
      (isClosed_le continuous_const hDc).inter (isClosed_eq hTrace continuous_const)
    have he : L j = ((fun a : SL(2, ℝ) => a • UpperHalfPlane.I) ⁻¹'
        Metric.closedBall UpperHalfPlane.I (j.val.2 : ℝ)) ∩
        {a : SL(2, ℝ) | (j.val.1 : ℝ) ≤ D a ∧ |Matrix.trace a.val| = 2} := by
      ext a
      simp only [L, mem_ofPred_eq, mem_inter_iff, mem_preimage, Metric.mem_closedBall,
        dist_comm (a • UpperHalfPlane.I)]
      exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    rw [he]
    exact hB.inter_right hClosed
  have hK (j : J) : IsCompact (K j) := (hL j).image QuotientGroup.continuous_mk
  have hHit (j : J) : MeasurableSet (hit (K j)) := by
    have he : hit (K j) = (miss (K j))ᶜ := by
      ext G
      change ((G.group : Set PSL2) ∩ K j).Nonempty ↔ ¬Disjoint (G.group : Set PSL2) (K j)
      simp [Set.disjoint_left, Set.nonempty_def]
    rw [he]
    have hO : IsOpen (miss (K j)) :=
      isOpen_generateFrom_of_mem (Or.inr ⟨K j,hK j,rfl⟩)
    exact hO.measurableSet.compl
  have hCover : shortParabolicMovers R = ⋃ j : J, K j := by
    ext a
    constructor
    · rintro ⟨⟨A, hA, hp⟩, hd0, hdR⟩
      have hShift : D A = dist UpperHalfPlane.I (a • UpperHalfPlane.I) := by
        rw [← hA, mk_smul]
      obtain ⟨p, hp0, hpd⟩ := exists_rat_btwn hd0
      obtain ⟨q, hdq, hqR⟩ := exists_rat_btwn hdR
      let j : J := ⟨(p,q), hp0, hqR⟩
      refine mem_iUnion.mpr ⟨j, A, ⟨?_, ?_, matrix_parabolic_abs_trace A hp⟩, hA⟩
      · rw [hShift]
        exact hpd.le
      · rw [hShift]
        exact hdq.le
    · intro h
      obtain ⟨j, A, hA, rfl⟩ := mem_iUnion.mp h
      have hShift : D A = dist UpperHalfPlane.I ((QuotientGroup.mk A : PSL2) • UpperHalfPlane.I) :=
        by rw [mk_smul]
      have hDp : 0 < D A := j.property.1.trans_le hA.1
      have hNe : (QuotientGroup.mk A : PSL2) ≠ 1 := by
        intro h1
        rw [hShift, h1, one_smul, dist_self] at hDp
        exact lt_irrefl _ hDp
      refine ⟨primitive_trace_two_parabolic hNe A rfl hA.2.2, ?_, ?_⟩
      · simpa only [← hShift] using hDp
      · rw [← hShift]
        exact hA.2.1.trans_lt j.property.2
  have he : shortParabolicRootEvent R = ⋃ j : J, hit (K j) := by
    ext G
    constructor
    · rintro ⟨a, ha, hp⟩
      have h : a ∈ shortParabolicMovers R := hp
      rw [hCover] at h
      obtain ⟨j, hj⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨j, a, ha, hj⟩
    · intro h
      obtain ⟨j, a, ha, hj⟩ := mem_iUnion.mp h
      refine ⟨a, ha, ?_⟩
      change a ∈ shortParabolicMovers R
      exact hCover.symm ▸ mem_iUnion.mpr ⟨j, hj⟩
  rw [he, hCover]
  exact ⟨MeasurableSet.iUnion (fun j => (hK j).isClosed.measurableSet), MeasurableSet.iUnion hHit⟩

theorem measurableSet_shortParabolicRootEvent (R : ℝ) :
    MeasurableSet (shortParabolicRootEvent R) :=
  (shortParabolic_measurable_events R).2

/-- The same rooted event as a measurable subset of one actual finite
window catalogue. -/
def shortParabolicWindowEvent (R : ℝ) : Set (Configuration PSL2) :=
  {q | ∃ a ∈ q.atoms, a ∈ shortParabolicMovers R}

theorem measurableSet_shortParabolicWindowEvent (R : ℝ) :
    MeasurableSet (shortParabolicWindowEvent R) := by
  have hM := (shortParabolic_measurable_events R).1
  have he : shortParabolicWindowEvent R = {q | q.countingMeasure (shortParabolicMovers R) ≠ 0} := by
    ext q
    rw [mem_ofPred_eq, configuration_count_eq_restrict, Measure.restrict_apply hM]
    constructor
    · rintro ⟨a, ha, hP⟩ hz
      have hsub : ({a} : Set PSL2) ⊆ shortParabolicMovers R ∩ (q.atoms : Set PSL2) :=
        singleton_subset_iff.mpr ⟨hP, ha⟩
      have hLe := measure_mono (μ := (Measure.count : Measure PSL2)) hsub
      rw [Measure.count_singleton, hz] at hLe
      norm_num at hLe
    · intro h
      by_contra! hn
      have hEmpty : shortParabolicMovers R ∩ (q.atoms : Set PSL2) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun a ha => hn ⟨a, ha.2, ha.1⟩
      exact h (by rw [hEmpty, measure_empty])
  rw [he]
  have hEval : Measurable (fun q : Configuration PSL2 => q.countingMeasure (shortParabolicMovers R)) :=
    (Measure.measurable_coe hM).comp ExpectedProof.measurable_countingMeasure
  exact ((measurableSet_singleton 0).compl.preimage hEval)

/-- A fixed window of radius at least R already determines the rooted event,
with the same numerical threshold and no primitive screening in the limit. -/
theorem shortParabolicRootEvent_iff_actual_window (G : SurfaceGroup)
    (R : ℝ) (n : ℕ) (hR : R ≤ n) :
    G.val ∈ shortParabolicRootEvent R ↔ actualFullWindow G n ∈ shortParabolicWindowEvent R := by
  constructor
  · rintro ⟨a, ha, hP, hpos, hshort⟩
    exact ⟨a, (mem_actualFullWindow G n a).mpr ⟨ha, hshort.le.trans hR⟩, hP, hpos, hshort⟩
  · rintro ⟨a, ha, hP⟩
    exact ⟨a, ((mem_actualFullWindow G n a).mp ha).1, hP⟩

/-- Evaluating the original rooted law on the cusp event uses precisely
one finite window pushforward. This is the input to fixed-window total
variation in the proof of (20.5). -/
theorem shortParabolicRootEvent_measure_eq_window
    (μ : Measure SurfaceGroup) (R : ℝ) (n : ℕ) (hR : R ≤ n) :
    μ {G | G.val ∈ shortParabolicRootEvent R} =
      (Measure.map (fun G => actualFullWindow G n) μ) (shortParabolicWindowEvent R) := by
  rw [Measure.map_apply (measurable_actual_full_window n) (measurableSet_shortParabolicWindowEvent R)]
  congr 1
  ext G
  exact shortParabolicRootEvent_iff_actual_window G R n hR

/-- At the true basepoint of a coherently lifted actual surface, the
PSL Borel event agrees with the signed SL short-parabolic event. -/
theorem shortParabolicRootEvent_iff_lift (G : SurfaceGroup) (l : SL2Lift (Deck G))
    [IsCancelSMul l.group ℍ] (R : ℝ) :
    G.val ∈ shortParabolicRootEvent R ↔
      ∃ a : l.group, a ≠ 1 ∧ |Matrix.trace (a : SL(2, ℝ)).val| = 2 ∧
        dist UpperHalfPlane.I ((a : SL(2, ℝ)) • UpperHalfPlane.I) < R := by
  constructor
  · rintro ⟨g, hg, hp, hd, hR⟩
    let γ : Deck G := ⟨g,hg⟩
    let a := l.equivalence.symm γ
    have ha : l.equivalence a = γ := l.equivalence.apply_symm_apply γ
    have hgNe : g ≠ 1 := by
      intro he
      rw [he, one_smul, dist_self] at hd
      exact lt_irrefl 0 hd
    have hne : a ≠ 1 := by
      intro he
      apply hgNe
      have h := ha.symm
      rw [he, map_one] at h
      exact congrArg Subtype.val h
    have hat : |Matrix.trace (a : SL(2, ℝ)).val| = 2 :=
      (WP.V5.Local.CoreEndsDictionary.lift_parabolic_iff G l a hne).mp (by rwa [ha])
    refine ⟨a,hne,hat,?_⟩
    have hProj := l.projects a
    rw [ha] at hProj
    change (QuotientGroup.mk (a : SL(2, ℝ)) : PSL2) = g at hProj
    rw [← hProj, mk_smul] at hR
    exact hR
  · rintro ⟨a,hne,ht,hR⟩
    let g := (l.equivalence a : PSL2)
    have hP := (WP.V5.Local.CoreEndsDictionary.lift_parabolic_iff G l a hne).mpr ht
    have hD : dist UpperHalfPlane.I ((a : SL(2, ℝ)) • UpperHalfPlane.I) > 0 := by
      apply dist_pos.mpr
      intro he
      exact hne (IsCancelSMul.eq_one_of_smul (show a • UpperHalfPlane.I = UpperHalfPlane.I from he.symm))
    refine ⟨g, (l.equivalence a).property, hP, ?_, ?_⟩
    · dsimp only [g]
      rwa [← l.projects, mk_smul]
    · dsimp only [g]
      rwa [← l.projects, mk_smul]

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis

/-- The actual Borel event is exactly membership in the original
circumference-b cusp tails at the rooted, coherently lifted quotient. -/
theorem actual_rooted_cusp_occupation_iff_borel
    (G : SurfaceGroup) (l : SL2Lift (Deck G)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (g : ParabolicCuspClass l.group → primitiveParabolics l.group)
    (P : ParabolicCuspClass l.group → SL(2, ℝ))
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid l.group) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨ inFrame (P c) (g c).val = -unipotent 1)
    (b : ℝ) (hb : 0 < b) :
    OrbitSurface.projection l.group UpperHalfPlane.I ∈ ⋃ c,
      OrbitSurface.projection l.group '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1 / b)) ↔
      G.val ∈ shortParabolicRootEvent (2 * Real.arsinh (b / 2)) := by
  rw [actual_cusp_occupation_iff_primitive_short_displacement l.group g P hClass hFrame b hb,
    primitive_short_parabolic_iff_short_parabolic, shortParabolicRootEvent_iff_lift G l]

end WP.V5.Local.BallBorel
