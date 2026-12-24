import Papers.WP.Proof.RandomGeometry.V5BCNative.LegacyBase.BCPrefixCemeteryMass
import Mathlib.Combinatorics.Enumerative.Catalan.Tree

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.BC

/-- Every actual coordinate of an admissible cell stays inside the finite angle box. -/
theorem admissible_coordinates_box (θ : ℝ) (T : Shape) (x : Coordinates T)
    (hx : Admissible θ T x) (i : Fin T.numNodes) :
    x i ∈ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi := by
  induction T generalizing θ with
  | nil => exact Fin.elim0 i
  | node a l r hl hr =>
    cases a
    obtain ⟨_, _, _, _, hleft, hright⟩ := hx
    by_cases hi : i.val = 0
    · have he : i = ⟨0, by simp only [BinaryTree.numNodes]; omega⟩ := Fin.ext hi
      rw [he]
      exact ⟨⟨(admissible_type_bounds _ _ _ hleft).1,
        (admissible_type_bounds _ _ _ hleft).2.le⟩,
        ⟨(admissible_type_bounds _ _ _ hright).1,
        (admissible_type_bounds _ _ _ hright).2.le⟩⟩
    · by_cases hil : i.val ≤ l.numNodes
      · let j : Fin l.numNodes := ⟨i.val - 1, by omega⟩
        have hj := hl _ (leftCoordinates l r x) hleft j
        have he : (⟨j.val + 1, by
            have := j.isLt
            simp only [BinaryTree.numNodes]
            omega⟩ : Fin (BinaryTree.node () l r).numNodes) = i := by
          apply Fin.ext
          dsimp only [j]
          omega
        simpa only [leftCoordinates, he] using hj
      · let j : Fin r.numNodes := ⟨i.val - l.numNodes - 1, by
          have := i.isLt
          simp only [BinaryTree.numNodes] at this
          omega⟩
        have hj := hr _ (rightCoordinates l r x) hright j
        have he : (⟨l.numNodes + j.val + 1, by
            have := j.isLt
            simp only [BinaryTree.numNodes]
            omega⟩ : Fin (BinaryTree.node () l r).numNodes) = i := by
          apply Fin.ext
          dsimp only [j]
          omega
        simpa only [rightCoordinates, he] using hj

/-- Fixed whole-cell volume is finite; no critical BC normalization is used. -/
theorem cellMeasure_univ_lt_top (θ : ℝ) (T : Shape) : cellMeasure θ T univ < ∞ := by
  rw [cellMeasure, Measure.restrict_apply_univ]
  let box : Set (Coordinates T) := pi univ fun _ ↦ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi
  have hsub : {x : Coordinates T | Admissible θ T x} ⊆ box := by
    intro x hx i _
    exact admissible_coordinates_box θ T x hx i
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  change (Measure.pi fun _ : Fin T.numNodes ↦ (volume : Measure (ℝ × ℝ)))
    (pi univ fun _ ↦ Icc (0 : ℝ) Real.pi ×ˢ Icc (0 : ℝ) Real.pi) < ∞
  rw [Measure.pi_pi]
  apply ENNReal.prod_lt_top
  intro i _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- There are only finitely many actual shapes with a fixed number of nonroot tips. -/
theorem finite_shapes_numLeaves (N : ℕ) : {T : Shape | T.numLeaves = N}.Finite := by
  apply (BinaryTree.treesOfNumNodesEq (N - 1)).finite_toSet.subset
  intro T hT
  apply BinaryTree.mem_treesOfNumNodesEq.mpr
  change T.numLeaves = N at hT
  rw [BinaryTree.numLeaves_eq_numNodes_succ] at hT
  omega

theorem treeCoefficient_lt_top (θ : ℝ) (N : ℕ) : treeCoefficient N θ < ∞ := by
  classical
  have hf := finite_shapes_numLeaves N
  rw [treeCoefficient, tsum_eq_sum (s := hf.toFinset)]
  · apply ENNReal.sum_lt_top.mpr
    intro T _
    split_ifs
    · exact cellMeasure_univ_lt_top θ T
    · exact ENNReal.zero_lt_top
  · intro T hT
    exact ite_eq_right (fun h ↦ hT (hf.mem_toFinset.mpr h))

/-- Strict constraints below the incoming root, giving an open subset of the actual cell. -/
def StrictCell (θ : ℝ) : (T : Shape) → Coordinates T → Prop
  | .nil, _ => True
  | .node () l r, x =>
    θ < (firstAngles l r x).1 + (firstAngles l r x).2 ∧
      (firstAngles l r x).1 + (firstAngles l r x).2 < Real.pi ∧
      0 < (firstAngles l r x).1 ∧ 0 < (firstAngles l r x).2 ∧
      StrictCell (firstAngles l r x).1 l (leftCoordinates l r x) ∧
      StrictCell (firstAngles l r x).2 r (rightCoordinates l r x)

@[fun_prop]
theorem continuous_firstAngles (l r : Shape) : Continuous (firstAngles l r) :=
  continuous_apply _

@[fun_prop]
theorem continuous_leftCoordinates (l r : Shape) : Continuous (leftCoordinates l r) := by
  exact continuous_pi fun _ ↦ continuous_apply _

@[fun_prop]
theorem continuous_rightCoordinates (l r : Shape) : Continuous (rightCoordinates l r) := by
  exact continuous_pi fun _ ↦ continuous_apply _

theorem isOpen_strictCell_joint (T : Shape) :
    IsOpen {p : ℝ × Coordinates T | StrictCell p.1 T p.2} := by
  induction T with
  | nil => exact isOpen_univ
  | node a l r hl hr =>
    cases a
    have hleft : Continuous fun p : ℝ × Coordinates (.node () l r) ↦
        ((firstAngles l r p.2).1, leftCoordinates l r p.2) := by fun_prop
    have hright : Continuous fun p : ℝ × Coordinates (.node () l r) ↦
        ((firstAngles l r p.2).2, rightCoordinates l r p.2) := by fun_prop
    have ha : Continuous fun p : ℝ × Coordinates (.node () l r) ↦
        (firstAngles l r p.2).1 := by fun_prop
    have hb : Continuous fun p : ℝ × Coordinates (.node () l r) ↦
        (firstAngles l r p.2).2 := by fun_prop
    exact (isOpen_lt continuous_fst (ha.add hb)).inter
      ((isOpen_lt (ha.add hb) continuous_const).inter
      ((isOpen_lt continuous_const ha).inter
      ((isOpen_lt continuous_const hb).inter
      ((hl.preimage hleft).inter (hr.preimage hright)))))

theorem strictCell_subset_admissible (θ : ℝ) (T : Shape) (x : Coordinates T)
    (hθ : 0 ≤ θ ∧ θ < Real.pi) (hx : StrictCell θ T x) : Admissible θ T x := by
  induction T generalizing θ with
  | nil => exact hθ
  | node a l r hl hr =>
    cases a
    obtain ⟨hs, hsπ, ha, hb, hleft, hright⟩ := hx
    exact ⟨hθ.1, hθ.2, hs, hsπ,
      hl _ _ ⟨ha.le, by linarith⟩ hleft,
      hr _ _ ⟨hb.le, by linarith⟩ hright⟩

/-- A single constant positive assignment provides a genuine interior point for every shape. -/
theorem strictCell_constant (T : Shape) (θ a : ℝ) (ha : 0 < a)
    (hθ : θ < 2 * a) (hπ : 2 * a < Real.pi) :
    StrictCell θ T (fun _ ↦ (a, a)) := by
  induction T generalizing θ with
  | nil => trivial
  | node v l r hl hr =>
    cases v
    change θ < a + a ∧ a + a < Real.pi ∧ 0 < a ∧ 0 < a ∧
      StrictCell a l (fun _ ↦ (a, a)) ∧ StrictCell a r (fun _ ↦ (a, a))
    exact ⟨by linarith, by linarith, ha, ha,
      hl a (by linarith), hr a (by linarith)⟩

theorem cellMeasure_univ_pos (θ : ℝ) (T : Shape) (hθ : 0 ≤ θ ∧ θ < Real.pi) :
    0 < cellMeasure θ T univ := by
  rw [cellMeasure, Measure.restrict_apply_univ]
  have hopen : IsOpen {x : Coordinates T | StrictCell θ T x} :=
    (isOpen_strictCell_joint T).preimage (continuous_const.prodMk continuous_id)
  have hnonempty : {x : Coordinates T | StrictCell θ T x}.Nonempty := by
    refine ⟨fun _ ↦ ((Real.pi + θ) / 4, (Real.pi + θ) / 4), ?_⟩
    exact strictCell_constant T θ _ (by linarith [Real.pi_pos]) (by linarith [hθ.2])
      (by linarith [hθ.2])
  have hpos : 0 < angleVolume T {x : Coordinates T | StrictCell θ T x} := by
    change 0 < (Measure.pi fun _ : Fin T.numNodes ↦ (volume : Measure (ℝ × ℝ))) _
    exact hopen.measure_pos _ hnonempty
  exact hpos.trans_le (measure_mono fun x hx ↦ strictCell_subset_admissible θ T x hθ hx)

/-- One actual binary-tree shape with n internal branchings. -/
def combShape : ℕ → Shape
  | 0 => .nil
  | n + 1 => .node () (combShape n) .nil

theorem combShape_numLeaves (n : ℕ) : (combShape n).numLeaves = n + 1 := by
  induction n with
  | zero => rfl
  | succ n hn => simp only [combShape, BinaryTree.numLeaves, hn]

theorem treeCoefficient_pos (θ : ℝ) (N : ℕ) (hθ : 0 ≤ θ ∧ θ < Real.pi) (hN : 0 < N) :
    0 < treeCoefficient N θ := by
  let T := combShape (N - 1)
  have hT : T.numLeaves = N := by rw [combShape_numLeaves]; omega
  apply (cellMeasure_univ_pos θ T hθ).trans_le
  unfold treeCoefficient
  exact (ite_eq_left hT : (if T.numLeaves = N then cellMeasure θ T univ else 0) = _).symm.le.trans
    (ENNReal.le_tsum (f := fun t : Shape ↦
      if t.numLeaves = N then cellMeasure θ t univ else 0) T)

/-- Stock coproduct of one cemetery state and all actual surviving prefixes. -/
abbrev PrefixWithCemetery (h : ℕ) := Unit ⊕ PrefixSpace h

/-- The original finite prefix measure with its actual early-tip atom adjoined. -/
def finitePrefixLaw (θ : ℝ) (N h : ℕ) : Measure (PrefixWithCemetery h) :=
  (finitePrefixOffCemetery θ N h).map Sum.inr +
    finiteCemeteryMass θ N h • Measure.dirac (Sum.inl ())

/-- Probability follows from true finite cell volumes and the literal mark partition. -/
theorem finitePrefixLaw_probability (θ : ℝ) (N h : ℕ)
    (hθ : 0 ≤ θ ∧ θ < Real.pi) (hN : 0 < N) : IsProbabilityMeasure (finitePrefixLaw θ N h) := by
  constructor
  rw [finitePrefixLaw, Measure.add_apply, Measure.map_apply measurable_inr MeasurableSet.univ]
  simp only [preimage_univ, Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ _),
    smul_eq_mul, mul_one]
  exact finite_prefix_mass_eq_one θ N h (ne_of_gt (treeCoefficient_pos θ N hθ hN))
    (ne_of_lt (treeCoefficient_lt_top θ N))

/-- Actual whole finite angle cells paired with their uniform ordinal nonroot tip. -/
abbrev FullMarkedCellSpace := Σ T : Shape, Coordinates T × Fin T.numLeaves

open Classical in
/-- The ordinary fixed-size law, before applying any prefix algorithm. -/
def finiteMarkedTreeLaw (θ : ℝ) (N : ℕ) : Measure FullMarkedCellSpace :=
  (treeCoefficient N θ)⁻¹ • Measure.sum fun T : Shape ↦
    if T.numLeaves = N then
      ((cellMeasure θ T).prod (uniformTip T).toMeasure).map
        (@Sigma.mk Shape (fun t : Shape ↦ Coordinates t × Fin t.numLeaves) T) else 0

theorem finiteMarkedTreeLaw_apply (θ : ℝ) (N : ℕ) (S : Set FullMarkedCellSpace)
    (hS : MeasurableSet S) : finiteMarkedTreeLaw θ N S = (treeCoefficient N θ)⁻¹ *
      ∑' T : Shape, if T.numLeaves = N then
        ((cellMeasure θ T).prod (uniformTip T).toMeasure)
          ((@Sigma.mk Shape (fun t : Shape ↦ Coordinates t × Fin t.numLeaves) T) ⁻¹' S)
        else 0 := by
  classical
  rw [finiteMarkedTreeLaw, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hS]
  congr 1
  apply tsum_congr
  intro T
  split_ifs
  · exact Measure.map_apply (measurable_sigma_inclusion T) hS
  · rfl

theorem finiteMarkedTreeLaw_univ (θ : ℝ) (N : ℕ) :
    finiteMarkedTreeLaw θ N univ = (treeCoefficient N θ)⁻¹ * treeCoefficient N θ := by
  rw [finiteMarkedTreeLaw_apply θ N univ MeasurableSet.univ]
  congr 1
  apply tsum_congr
  intro T
  simp only [preimage_univ, ← univ_prod_univ, Measure.prod_prod, measure_univ, mul_one]

theorem finiteMarkedTreeLaw_probability (θ : ℝ) (N : ℕ)
    (hθ : 0 ≤ θ ∧ θ < Real.pi) (hN : 0 < N) :
    IsProbabilityMeasure (finiteMarkedTreeLaw θ N) := by
  constructor
  rw [finiteMarkedTreeLaw_univ]
  exact ENNReal.inv_mul_cancel (ne_of_gt (treeCoefficient_pos θ N hθ hN))
    (ne_of_lt (treeCoefficient_lt_top θ N))

theorem measurableSet_markedCemetery (h : ℕ) :
    MeasurableSet {q : FullMarkedCellSpace | markedPrefix h q.1 q.2.2 = none} := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro T
  change MeasurableSet {q : Coordinates T × Fin T.numLeaves | markedPrefix h T q.2 = none}
  exact measurable_snd ((Set.to_countable {i : Fin T.numLeaves |
    markedPrefix h T i = none}).measurableSet)

/-- The cemetery atom is exactly the early-tip event in the same ordinary marked-tree law. -/
theorem finiteMarkedTreeLaw_cemetery (θ : ℝ) (N h : ℕ) :
    finiteMarkedTreeLaw θ N {q | markedPrefix h q.1 q.2.2 = none} = finiteCemeteryMass θ N h := by
  classical
  rw [finiteMarkedTreeLaw_apply _ _ _ (measurableSet_markedCemetery h), finiteCemeteryMass]
  congr 1
  apply tsum_congr
  intro T
  by_cases hT : T.numLeaves = N
  · simp only [ite_eq_left hT]
    have he : (@Sigma.mk Shape (fun t : Shape ↦ Coordinates t × Fin t.numLeaves) T) ⁻¹'
        {q : FullMarkedCellSpace | markedPrefix h q.1 q.2.2 = none} =
        univ ×ˢ {i : Fin T.numLeaves | markedPrefix h T i = none} := by
      ext q
      simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, true_and]
    rw [he, Measure.prod_prod]
  · simp only [ite_eq_right hT]

/-- Depth zero cannot reach a tip too early, including the single-edge whole tree. -/
theorem finiteCemeteryMass_depth_zero (θ : ℝ) (N : ℕ) : finiteCemeteryMass θ N 0 = 0 := by
  classical
  simp [finiteCemeteryMass, cemeteryRawMass, markedPrefix]

/-- The atom in the constructed prefix probability is the true ordinary early-tip probability. -/
theorem finitePrefixLaw_cemetery (θ : ℝ) (N h : ℕ) :
    finitePrefixLaw θ N h {Sum.inl ()} =
      finiteMarkedTreeLaw θ N {q | markedPrefix h q.1 q.2.2 = none} := by
  have hS : MeasurableSet ({Sum.inl ()} : Set (PrefixWithCemetery h)) := by
    simpa only [image_singleton] using
      (measurableSet_singleton () : MeasurableSet ({()} : Set Unit)).inl_image
  have he : (Sum.inr : PrefixSpace h → PrefixWithCemetery h) ⁻¹' {Sum.inl ()} = ∅ := by
    ext x
    simp
  rw [finiteMarkedTreeLaw_cemetery, finitePrefixLaw, Measure.add_apply,
    Measure.map_apply measurable_inr hS, he, measure_empty, zero_add, Measure.smul_apply,
    Measure.dirac_apply_of_mem (mem_singleton _), smul_eq_mul, mul_one]

end WP.V5.BC
