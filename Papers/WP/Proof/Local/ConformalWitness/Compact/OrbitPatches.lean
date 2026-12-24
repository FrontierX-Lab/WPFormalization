import Papers.WP.Proof.Local.ConformalWitness.Compact.CollisionBorel
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

/-! Actual thickened finite orbit patches. Root-distance and positive thickness
screens give a single FULL-window test for every possible deck collision. -/

noncomputable section

open Set MeasureTheory Topology
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.Compact

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WindowGroup
open WP.V5.Local.Factorial WP.V5.Local.ConformalWitness WP.V5.Local.AxisIntersection

/-- A concrete compact geometric patch, including its entire metric balls. -/
def orbitPatch {j : ℕ} (k : ℕ) (a : Fin j → PSL2) : Set ℍ :=
  ⋃ i : Fin j, Metric.closedBall ((a i) • UpperHalfPlane.I) (1 / ((k : ℝ) + 1))

theorem isCompact_orbitPatch {j : ℕ} (k : ℕ) (a : Fin j → PSL2) :
    IsCompact (orbitPatch k a) :=
  isCompact_iUnion fun _ => isCompact_closedBall _ _

theorem orbitPatch_subset_root_ball {j : ℕ} (n k : ℕ) (a : Fin j → PSL2)
    (ha : ∀ i, displacement (a i) ≤ (n : ℝ)) :
    orbitPatch k a ⊆ Metric.closedBall UpperHalfPlane.I ((n : ℝ) + 1) := by
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hz
  have hr : 1 / ((k : ℝ) + 1) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hc : dist ((a i) • UpperHalfPlane.I) UpperHalfPlane.I ≤ (n : ℝ) := by
    simpa only [displacement, smul_eq_act, dist_comm] using ha i
  exact (dist_triangle z ((a i) • UpperHalfPlane.I) UpperHalfPlane.I).trans
    (add_le_add (hi.trans hr) hc) |>.trans_eq (by ring)

/-- The last tuple entry is a nonidentity deck collision; the other entries
are actual nearby orbit centers. No geometric-property field is an input. -/
def tuplePatchCollision (j n k : ℕ) : Set (Fin (j + 1) → PSL2) :=
  {a | (∀ i : Fin j, displacement (a i.castSucc) ≤ (n : ℝ)) ∧
    a (Fin.last j) ≠ 1 ∧ collides (orbitPatch k (fun i : Fin j => a i.castSucc)) (a (Fin.last j))}

theorem measurableSet_tuplePatchCollision (j n k : ℕ) :
    MeasurableSet (tuplePatchCollision j n k) := by
  let T : Set ((Fin (j + 1) → PSL2) × (ℍ × ℍ)) := {q |
    (∃ i : Fin j, dist q.2.1 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)) ∧
    (∃ i : Fin j, dist q.2.2 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)) ∧
    (q.1 (Fin.last j)) • q.2.1 = q.2.2}
  have hfirst : IsClosed {q : (Fin (j + 1) → PSL2) × (ℍ × ℍ) |
      ∃ i : Fin j, dist q.2.1 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} := by
    have he : {q : (Fin (j + 1) → PSL2) × (ℍ × ℍ) |
        ∃ i : Fin j, dist q.2.1 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} =
        ⋃ i : Fin j, {q | dist q.2.1 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) continuous_const
  have hsecond : IsClosed {q : (Fin (j + 1) → PSL2) × (ℍ × ℍ) |
      ∃ i : Fin j, dist q.2.2 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} := by
    have he : {q : (Fin (j + 1) → PSL2) × (ℍ × ℍ) |
        ∃ i : Fin j, dist q.2.2 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} =
        ⋃ i : Fin j, {q | dist q.2.2 ((q.1 i.castSucc) • UpperHalfPlane.I) ≤ 1 / ((k : ℝ) + 1)} := by
      ext q
      simp only [mem_ofPred_eq, mem_iUnion]
    rw [he]
    exact isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) continuous_const
  have hT : IsClosed T := hfirst.inter (hsecond.inter (isClosed_eq (by fun_prop) (by fun_prop)))
  let B := Metric.closedBall UpperHalfPlane.I ((n : ℝ) + 1)
  have hc := isClosed_exists_mem_compact T hT (B ×ˢ B)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have hb : MeasurableSet {a : Fin (j + 1) → PSL2 |
      ∀ i : Fin j, displacement (a i.castSucc) ≤ (n : ℝ)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (isClosed_le (TupleIntegral.continuous_displacement.comp (continuous_apply i.castSucc))
        continuous_const).measurableSet
  have hne : MeasurableSet {a : Fin (j + 1) → PSL2 | a (Fin.last j) ≠ 1} :=
    (measurableSet_eq_fun (measurable_pi_apply (Fin.last j)) measurable_const).compl
  have hm := hb.inter (hne.inter hc.measurableSet)
  convert hm using 1
  ext a
  simp only [tuplePatchCollision, T, mem_ofPred_eq, mem_inter_iff]
  constructor
  · rintro ⟨ha, hne, z, hz, hgz⟩
    have hbound := orbitPatch_subset_root_ball n k (fun i : Fin j => a i.castSucc) ha
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    obtain ⟨l, hl⟩ := mem_iUnion.mp hgz
    exact ⟨ha, hne, (z, (a (Fin.last j)) • z),
      ⟨hbound (mem_iUnion.mpr ⟨i, hi⟩), hbound (mem_iUnion.mpr ⟨l, hl⟩)⟩,
      ⟨i, hi⟩, ⟨l, hl⟩, rfl⟩
  · rintro ⟨ha, hne, p, _, ⟨i, hi⟩, ⟨l, hl⟩, he⟩
    exact ⟨ha, hne, p.1, mem_iUnion.mpr ⟨i, hi⟩,
      he.symm ▸ mem_iUnion.mpr ⟨l, hl⟩⟩

/-- Every geometric center and every collision element is in this one FULL
window; hence the actual subgroup witness has a single finite-window test. -/
theorem group_patch_collision_iff_single_window (Gamma : SurfaceGroup) (j n k : ℕ) :
    groupHasTuple (j + 1) (tuplePatchCollision j n k) Gamma ↔
      hasTuple (j + 1) (tuplePatchCollision j n k)
        (actualFullWindow Gamma (2 * (n + 1))) := by
  constructor
  · rintro ⟨a, ha, hcenter, hne, hcollision⟩
    refine ⟨a, ?_, hcenter, hne, hcollision⟩
    intro i
    apply (mem_actualFullWindow Gamma (2 * (n + 1)) (a i)).mpr
    refine ⟨ha i, ?_⟩
    refine Fin.lastCases ?_ (fun l => ?_) i
    · have hb := displacement_le_twice_of_collides
        (orbitPatch_subset_root_ball n k (fun l : Fin j => a l.castSucc) hcenter) hcollision
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hb
    · have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      have h := hcenter l
      push_cast
      linarith
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, fun i => ((mem_actualFullWindow Gamma (2 * (n + 1)) (a i)).mp (ha i)).1, hp⟩

/-- The geometric pattern is exactly failure of injectivity of the SAME
original orbit projection on an actual thickened finite orbit patch. -/
theorem group_patch_collision_iff_projection_not_inj
    (Gamma : SurfaceGroup) (j n k : ℕ) :
    groupHasTuple (j + 1) (tuplePatchCollision j n k) Gamma ↔
      ∃ a : Fin j → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧
        (∀ i, displacement (a i) ≤ (n : ℝ)) ∧
        ¬InjOn (projection Gamma) (orbitPatch k a) := by
  constructor
  · rintro ⟨a, ha, hc, hne, hcol⟩
    refine ⟨fun i => a i.castSucc, fun i => ha i.castSucc, hc, ?_⟩
    intro hi
    have hb : orbitPatch k (fun i : Fin j => a i.castSucc) ⊆
        Metric.closedBall UpperHalfPlane.I ((n + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        orbitPatch_subset_root_ball n k (fun i : Fin j => a i.castSucc) hc
    have hw := mem_full_window_of_collides Gamma (n + 1) hb (ha (Fin.last j)) hcol
    exact (projection_injOn_iff_no_window_collision Gamma (n + 1) hb).mp hi
      (a (Fin.last j)) hw hne hcol
  · rintro ⟨a, ha, hc, hnot⟩
    have hb : orbitPatch k a ⊆ Metric.closedBall UpperHalfPlane.I ((n + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using orbitPatch_subset_root_ball n k a hc
    rw [projection_injOn_iff_no_window_collision Gamma (n + 1) hb] at hnot
    push Not at hnot
    obtain ⟨g, hg, hne, hcol⟩ := hnot
    refine ⟨Fin.snoc a g, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun l => ?_) i
      · simpa only [Fin.snoc_last] using
          ((mem_actualFullWindow Gamma (2 * (n + 1)) g).mp hg).1
      · simpa only [Fin.snoc_castSucc] using ha l
    · simpa only [tuplePatchCollision, mem_ofPred_eq, Fin.snoc_castSucc, Fin.snoc_last] using
        (show (∀ i, displacement (a i) ≤ (n : ℝ)) ∧ g ≠ 1 ∧ collides (orbitPatch k a) g from
          ⟨hc, hne, hcol⟩)

/-- Borel recognition concerns the actual original quotient patch, rather
than a chosen finite graph or an assumed geometry-result field. -/
theorem measurableSet_exists_noninjective_orbitPatch (j n k : ℕ) :
    MeasurableSet {Gamma : SurfaceGroup |
      ∃ a : Fin j → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧
        (∀ i, displacement (a i) ≤ (n : ℝ)) ∧
        ¬InjOn (projection Gamma) (orbitPatch k a)} := by
  have he : {Gamma : SurfaceGroup |
      ∃ a : Fin j → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧
        (∀ i, displacement (a i) ≤ (n : ℝ)) ∧
        ¬InjOn (projection Gamma) (orbitPatch k a)} =
      {Gamma | groupHasTuple (j + 1) (tuplePatchCollision j n k) Gamma} := by
    ext Gamma
    exact (group_patch_collision_iff_projection_not_inj Gamma j n k).symm
  rw [he]
  exact measurableSet_groupHasTuple (j + 1) _ (measurableSet_tuplePatchCollision j n k)

end WP.V5.Local.ConformalWitness.Compact
