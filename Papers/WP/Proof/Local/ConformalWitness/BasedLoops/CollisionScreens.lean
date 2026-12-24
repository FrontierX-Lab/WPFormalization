import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.NativeSegments
import Papers.WP.Proof.Local.AxisIntersection.Intersection

/-! Exact geometric bad collisions are countable unions of closed compact-
parameter screens. The allowed parameter sets describe simple circles and
root-only intersection, rather than an assumed topology conclusion. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.BasedLoops

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.AxisIntersection

/-- Only equality and the two endpoint identifications are allowed for one
simple projected closed path. -/
def selfAllowed : Set (unitInterval × unitInterval) :=
  {u | u.1 = u.2 ∨ u = (0, 1) ∨ u = (1, 0)}

/-- Two projected circles may meet at their common original root only. -/
def crossAllowed : Set (unitInterval × unitInterval) :=
  ({0, 1} : Set unitInterval) ×ˢ ({0, 1} : Set unitInterval)

theorem isClosed_selfAllowed : IsClosed selfAllowed := by
  change IsClosed ({u : unitInterval × unitInterval | u.1 = u.2} ∪
    ({(0, 1)} ∪ {(1, 0)}))
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_singleton.union isClosed_singleton)

theorem selfAllowed_nonempty : selfAllowed.Nonempty := ⟨(0, 0), Or.inl rfl⟩

theorem isClosed_crossAllowed : IsClosed crossAllowed :=
  ((Set.finite_singleton (1 : unitInterval)).insert 0).isClosed.prod
    ((Set.finite_singleton (1 : unitInterval)).insert 0).isClosed

theorem crossAllowed_nonempty : crossAllowed.Nonempty := by
  exact ⟨(0, 0), by simp [crossAllowed]⟩

/-- A strictly positive, countably exhaustive distance from the allowed
closed parameter relation. -/
def separationScreen (A : Set (unitInterval × unitInterval)) (m : ℕ) :
    Set (unitInterval × unitInterval) :=
  {u | 1 / ((m : ℝ) + 1) ≤ Metric.infDist u A}

theorem isClosed_separationScreen (A : Set (unitInterval × unitInterval)) (m : ℕ) :
    IsClosed (separationScreen A m) :=
  isClosed_le continuous_const (Metric.continuous_infDist_pt A)

theorem notMem_iff_exists_screen {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) (u : unitInterval × unitInterval) :
    u ∉ A ↔ ∃ m : ℕ, u ∈ separationScreen A m := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt ((hA.notMem_iff_infDist_pos hne).mp h)
    exact ⟨m, hm.le⟩
  · rintro ⟨m, hm⟩
    apply (hA.notMem_iff_infDist_pos hne).mpr
    exact (show 0 < 1 / ((m : ℝ) + 1) by positivity).trans_le hm

/-- Input consists of two actual PSL chords and one actual deck map. -/
def collisionBadScreen (A : Set (unitInterval × unitInterval)) (m : ℕ) :
    Set ((PSL2 × PSL2) × PSL2) :=
  {p | ∃ u ∈ separationScreen A m, p.2 • segment p.1.1 u.1 = segment p.1.2 u.2}

theorem isClosed_collisionBadScreen (A : Set (unitInterval × unitInterval)) (m : ℕ) :
    IsClosed (collisionBadScreen A m) := by
  let T : Set (((PSL2 × PSL2) × PSL2) × (unitInterval × unitInterval)) :=
    {p | p.1.2 • segment p.1.1.1 p.2.1 = segment p.1.1.2 p.2.2}
  have ha : Continuous (fun p : (((PSL2 × PSL2) × PSL2) × (unitInterval × unitInterval)) =>
      segment p.1.1.1 p.2.1) :=
    continuous_segment.comp (continuous_fst.fst.fst.prodMk continuous_snd.fst)
  have hb : Continuous (fun p : (((PSL2 × PSL2) × PSL2) × (unitInterval × unitInterval)) =>
      segment p.1.1.2 p.2.2) :=
    continuous_segment.comp (continuous_fst.fst.snd.prodMk continuous_snd.snd)
  have hT : IsClosed T := isClosed_eq (continuous_fst.snd.smul ha) hb
  exact isClosed_exists_mem_compact T hT (separationScreen A m)
    (isClosed_separationScreen A m).isCompact

def collisionBad (A : Set (unitInterval × unitInterval)) :
    Set ((PSL2 × PSL2) × PSL2) :=
  {p | ∃ u : unitInterval × unitInterval, u ∉ A ∧
    p.2 • segment p.1.1 u.1 = segment p.1.2 u.2}

theorem collisionBad_eq_iUnion {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) :
    collisionBad A = ⋃ m : ℕ, collisionBadScreen A m := by
  ext p
  constructor
  · rintro ⟨u, hu, he⟩
    obtain ⟨m, hm⟩ := (notMem_iff_exists_screen hA hne u).mp hu
    exact mem_iUnion.mpr ⟨m, u, hm, he⟩
  · intro h
    obtain ⟨m, u, hu, he⟩ := mem_iUnion.mp h
    exact ⟨u, (notMem_iff_exists_screen hA hne u).mpr ⟨m, hu⟩, he⟩

theorem measurableSet_collisionBad {A : Set (unitInterval × unitInterval)}
    (hA : IsClosed A) (hne : A.Nonempty) : MeasurableSet (collisionBad A) := by
  rw [collisionBad_eq_iUnion hA hne]
  exact MeasurableSet.iUnion fun m => (isClosed_collisionBadScreen A m).measurableSet

end WP.V5.Local.ConformalWitness.BasedLoops
