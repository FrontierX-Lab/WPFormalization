import Papers.WP.Proof.Geometry.CompactMeasuredComparison
import Mathlib.Topology.MetricSpace.Gluing

/-! A finite labelled approximation of a compact pointed measured space in
its original sum-cost GHP distance. -/

noncomputable section
set_option autoImplicit false
open Metric Set MeasureTheory
open scoped ENNReal

namespace WP.V5.MeasuredGeometry

/-- A compact metric space admits a finite Borel choice of nearby points,
with its specified root included in the net. -/
theorem exists_borel_finite_net {A : Type*} [MetricSpace A] [CompactSpace A]
    [MeasurableSpace A] [BorelSpace A] (root : A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (centers : Fin (n+1) → A) (assign : A → Fin (n+1)),
      centers 0 = root ∧ Measurable assign ∧ ∀ z, dist z (centers (assign z)) < ε := by
  classical
  obtain ⟨s, _, hs, hCover⟩ := (isCompact_univ : IsCompact (univ : Set A)).finite_cover_balls hε
  let : Fintype s := hs.fintype
  let n := Fintype.card s
  let e : s ≃ Fin n := Fintype.equivFin s
  let centers : Fin (n+1) → A := Fin.cases root (fun i => (e.symm i).val)
  have hNear (z : A) : ∃ i, dist z (centers i) < ε := by
    have h := hCover (mem_univ z)
    rcases mem_iUnion.mp h with ⟨y,hy⟩
    rcases mem_iUnion.mp hy with ⟨hys,hyz⟩
    refine ⟨(e ⟨y,hys⟩).succ, ?_⟩
    simpa only [centers, Fin.cases_succ, Equiv.symm_apply_apply, mem_ball] using hyz
  let p (z : A) (j : ℕ) : Prop := ∃ hj : j < n+1, dist z (centers ⟨j,hj⟩) < ε
  have hExists (z : A) : ∃ j, p z j := by
    obtain ⟨i,hi⟩ := hNear z
    exact ⟨i.val,i.isLt,hi⟩
  have hMeas (j : ℕ) : MeasurableSet {z : A | p z j} := by
    by_cases hj : j < n+1
    · have hSet : {z : A | p z j} = ball (centers ⟨j,hj⟩) ε := by
        ext z
        change (∃ hj : j < n+1, dist z (centers ⟨j,hj⟩) < ε) ↔
          dist z (centers ⟨j,hj⟩) < ε
        exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨hj,h⟩⟩
      rw [hSet]
      exact isOpen_ball.measurableSet
    · have hSet : {z : A | p z j} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hj hz.choose
      rw [hSet]
      exact MeasurableSet.empty
  let assign (z : A) : Fin (n+1) :=
    ⟨Nat.find (hExists z), (Nat.find_spec (hExists z)).choose⟩
  let label (j : ℕ) : Fin (n+1) := ⟨j % (n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  have hLabel := (measurable_of_countable label).comp (measurable_find hExists hMeas)
  have hAssign : Measurable assign := by
    convert hLabel using 1
    funext z
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (Nat.find_spec (hExists z)).choose).symm
  exact ⟨n, centers, assign, rfl, hAssign, fun z => (Nat.find_spec (hExists z)).choose_spec⟩

/-- gluing the two labelled carriers at distance `ε` gives GHP cost at most
`5ε` when the geometric and measure approximations have the stated mesh. -/
theorem compactGHP_le_of_label_approximation (X Y : CompactPointedMeasured)
    {ι A : Type} [MeasurableSpace A] (μ : Measure A)
    (u : A → X) (label : A → ι) (f : ι → X) (g : ι → Y) (i₀ : ι)
    {ε : ℝ} (hε : 0 < ε) (hRootX : f i₀ = X.root) (hRootY : g i₀ = Y.root)
    (hDist : ∀ i j, |dist (f i) (f j) - dist (g i) (g j)| ≤ 2*ε)
    (hu : Function.Surjective u) (hg : Function.Surjective g)
    (hNear : ∀ a, dist (u a) (f (label a)) ≤ ε)
    (huMeas : Measurable u) (hLabel : Measurable (g ∘ label))
    (hMassX : μ.map u = X.measure)
    (hMassY : ∀ s : Set Y, MeasurableSet s →
      Y.measure s ≤ (μ.map (g ∘ label)) s ∧
      (μ.map (g ∘ label)) s ≤ Y.measure s + ENNReal.ofReal ε) :
    compactGHP X.toPointedMeasured Y.toPointedMeasured ≤ 5*ε := by
  let : Nonempty ι := ⟨i₀⟩
  let m := glueMetricApprox f g ε hε hDist
  let : MetricSpace (X ⊕ Y) := m
  let : TopologicalSpace (X ⊕ Y) := m.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace (X ⊕ Y) := borel (X ⊕ Y)
  let : BorelSpace (X ⊕ Y) := ⟨rfl⟩
  let l : X → X ⊕ Y := Sum.inl
  let k : Y → X ⊕ Y := Sum.inr
  have hl : Isometry l := Isometry.of_dist_eq (fun x y => glueDist.eq_1 f g ε x y)
  have hk : Isometry k := Isometry.of_dist_eq (fun x y => glueDist.eq_2 f g ε x y)
  have hCross (i : ι) : dist (l (f i)) (k (g i)) = ε := glueDist_glued_points f g ε i
  let p : A → X ⊕ Y := l ∘ u
  let q : A → X ⊕ Y := k ∘ (g ∘ label)
  have hp : Measurable p := hl.continuous.measurable.comp huMeas
  have hq : Measurable q := hk.continuous.measurable.comp hLabel
  have hClose (a : A) : dist (p a) (q a) ≤ 2*ε := by
    calc
      _ ≤ dist (l (u a)) (l (f (label a))) + dist (l (f (label a))) (k (g (label a))) :=
        dist_triangle _ _ _
      _ ≤ 2*ε := by rw [hl.dist_eq, hCross]; linarith only [hNear a]
  have hHaus : hausdorffDist (range l) (range k) ≤ 2*ε := by
    apply hausdorffDist_le_of_mem_dist (by positivity)
    · rintro _ ⟨x,rfl⟩
      obtain ⟨a,rfl⟩ := hu x
      exact ⟨q a,⟨g (label a),rfl⟩,hClose a⟩
    · rintro _ ⟨y,rfl⟩
      obtain ⟨i,rfl⟩ := hg y
      refine ⟨l (f i),⟨f i,rfl⟩,?_⟩
      rw [dist_comm, hCross]
      linarith only [hε]
  have hMapX : μ.map p = X.measure.map l := by
    rw [← Measure.map_map hl.continuous.measurable huMeas, hMassX]
  have hMapY (s : Set (X ⊕ Y)) (hs : MeasurableSet s) :
      (Y.measure.map k) s ≤ (μ.map q) s ∧
      (μ.map q) s ≤ (Y.measure.map k) s + ENNReal.ofReal ε := by
    have hkm : Measurable k := hk.continuous.measurable
    rw [← Measure.map_map hkm hLabel, Measure.map_apply hkm hs, Measure.map_apply hkm hs]
    exact hMassY _ (hkm hs)
  have hLP : levyProkhorovDist (X.measure.map l) (Y.measure.map k) ≤ 2*ε := by
    apply ENNReal.toReal_le_of_le_ofReal (by positivity)
    apply levyProkhorovEDist_le_of_forall
    intro t B ht htop hB
    have htReal : 2*ε < t.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos ht.bot_lt.ne' htop.ne)).mp
        (by simpa only [ENNReal.ofReal_toReal htop.ne] using ht)
    have hErr : ENNReal.ofReal ε ≤ t := by
      rw [← ENNReal.ofReal_toReal htop.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith only [htReal,hε])
    have hT : MeasurableSet (thickening t.toReal B) := isOpen_thickening.measurableSet
    have hTransport {a b : A → X ⊕ Y} (ha : Measurable a) (hb : Measurable b)
        (hab : ∀ z, dist (a z) (b z) ≤ 2*ε) :
        (μ.map a) B ≤ (μ.map b) (thickening t.toReal B) := by
      rw [Measure.map_apply ha hB, Measure.map_apply hb hT]
      apply measure_mono
      intro z hz
      exact mem_thickening_iff.mpr ⟨a z,hz,(dist_comm _ _).trans_lt ((hab z).trans_lt htReal)⟩
    rw [← hMapX]
    constructor
    · calc
        _ ≤ (μ.map q) (thickening t.toReal B) := hTransport hp hq hClose
        _ ≤ _ := (hMapY _ hT).2.trans (add_le_add_right hErr _)
    · calc
        _ ≤ (μ.map q) B := (hMapY _ hB).1
        _ ≤ (μ.map p) (thickening t.toReal B) :=
          hTransport hq hp (fun a => (dist_comm _ _).trans_le (hClose a))
        _ ≤ _ := le_add_of_nonneg_right bot_le
  have hInf : compactGHP X.toPointedMeasured Y.toPointedMeasured ≤
      commonAmbientGHPCost X.toPointedMeasured Y.toPointedMeasured m :=
    csInf_le (CompactMeasuredComparison.ghp_cost_set_bddBelow X Y) ⟨m,⟨hl,hk⟩,rfl⟩
  refine hInf.trans ?_
  change dist (l X.root) (k Y.root) + hausdorffDist (range l) (range k) +
    levyProkhorovDist (X.measure.map l) (Y.measure.map k) ≤ 5*ε
  rw [← hRootX, ← hRootY, hCross]
  linarith only [hHaus,hLP]

end WP.V5.MeasuredGeometry
