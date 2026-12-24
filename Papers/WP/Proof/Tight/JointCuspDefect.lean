import Papers.WP.Proof.Tight.JointTightStringFlow
import Papers.WP.Proof.Marked.ExternalBoundaryPermutation
/-! Releasing a protected cusp on the actual labelled WP space.
All intermediate restrictions will be defined on the same moduli space.
Only new competitors of positive protected boundaries contribute. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspDefect

open Set Filter MeasureTheory External
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedSource
open scoped UpperHalfPlane MatrixGroups ENNReal

variable {R : CofiniteSurfaceGroup} {g n p k : ℕ}

def freeSet (P : PeripheralSystem R.val n) (m : ℕ) : Set (Deck R.val) :=
  {a | ∃ i, m ≤ i.val ∧ P.generator i = a}

def relation (P : PeripheralSystem R.val n) (m : ℕ) (a b : Deck R.val) : Prop :=
  pslConjugateOrInverse a b ∨ a * b⁻¹ ∈ Subgroup.normalClosure (freeSet P m)

def projection (P : PeripheralSystem R.val n) (m : ℕ) :
    ReferenceUnorientedWord R → Quot (relation P m) :=
  Quot.lift (Quot.mk _) (fun _ _ h => Quot.sound (Or.inl h))

lemma freeSet_antitone (P : PeripheralSystem R.val n) {m r : ℕ} (hm : m ≤ r) :
    freeSet P r ⊆ freeSet P m := by
  rintro a ⟨i, hi, rfl⟩
  exact ⟨i, hm.trans hi, rfl⟩

lemma projection_mono (P : PeripheralSystem R.val n) {m r : ℕ} (hm : m ≤ r)
    {a b : ReferenceUnorientedWord R} (he : projection P r a = projection P r b) :
    projection P m a = projection P m b := by
  let e : Quot (relation P r) → Quot (relation P m) :=
    Quot.lift (Quot.mk _) (by
      intro x y h
      apply Quot.sound
      exact h.imp_right (fun h' => Subgroup.normalClosure_mono (freeSet_antitone P hm) h'))
  have hp (w : ReferenceUnorientedWord R) : projection P m w = e (projection P r w) := by
    induction w using Quot.ind with
    | _ a => rfl
  rw [hp a, hp b, he]

lemma freeSet_eq (P : PeripheralSystem R.val (p + k)) :
    freeSet P p = range fun j : Fin k => P.generator (Fin.natAdd p j) := by
  ext a
  constructor
  · rintro ⟨i, hi, rfl⟩
    let j : Fin k := ⟨i.val - p, by omega⟩
    refine ⟨j, congrArg P.generator ?_⟩
    apply Fin.ext
    simp only [j, Fin.val_natAdd]
    omega
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.natAdd p j, by simp, rfl⟩

open Protected

lemma projection_eq_capped (P : PeripheralSystem R.val (p + k))
    (a b : ReferenceUnorientedWord R) :
    projection P p a = projection P p b ↔
      cappedWord (p := p) (k := k) P a = cappedWord (p := p) (k := k) P b := by
  have hr : relation P p = fillRelation (p := p) (k := k) P := by
    funext x y
    rw [relation, freeSet_eq, fillRelation]
  induction a using Quot.ind with
  | _ x =>
    induction b using Quot.ind with
    | _ y =>
      change Quot.mk (relation P p) x = Quot.mk (relation P p) y ↔
        Quot.mk (fillRelation (p := p) (k := k) P) x = Quot.mk (fillRelation (p := p) (k := k) P) y
      rw [hr]

variable {P : PeripheralSystem R.val n} {A : Fin n → ℝ}

def good (m : ℕ) (x : BorderedWP.MarkedClass P A) : Prop :=
  ∀ i, 0 < A i → ∀ c : Cycle P,
    projection P m c.val = projection P m (boundary P i).val → cycleLength x c ≤ A i →
      c = boundary P i

lemma good_mono (x : BorderedWP.MarkedClass P A) {m r : ℕ} (hm : m ≤ r)
    (h : good m x) : good r x := fun i hi c he => h i hi c (projection_mono P hm he)

def admissible (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) : Set (actualWPModuli g n A) :=
  {X | good m (marking g n A X)}

lemma admissible_mono (g n : ℕ) (A : Fin n → ℝ) {m r : ℕ} (hm : m ≤ r) :
    admissible g n A m ⊆ admissible g n A r := fun X h => good_mono (marking g n A X) hm h

lemma measurable_admissible (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) :
    MeasurableSet (admissible g n A m) := by
  classical
  by_cases h : Stable g n ∧ ∀ i, 0 ≤ A i
  · let P := actualWPPeripheral g n h.1
    let σ := (exists_marking g n h.1 A h.2).choose
    have hσ : Measurable σ := (exists_marking g n h.1 A h.2).choose_spec.1
    change MeasurableSet {X : actualWPModuli g n A |
      ∀ i, 0 < A i → ∀ c : Cycle P,
        projection P m c.val = projection P m (boundary P i).val →
        cycleLength (σ X) c ≤ A i → c = boundary P i}
    rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    by_cases hi : 0 < A i
    · simp only [hi, true_implies]
      rw [ofPred_forall]
      refine MeasurableSet.iInter fun c => ?_
      by_cases he : projection P m c.val = projection P m (boundary P i).val
      · by_cases hc : c = boundary P i
        · simp [hc]
        · simp only [he, hc, true_implies, imp_false, not_le]
          exact measurableSet_lt measurable_const ((measurable_cycleLength c).comp hσ)
      · simp [he]
    · simp [hi]
  · rw [eq_empty_of_forall_notMem (s := admissible g n A m)
      (fun X _ => h (wpSlice_admissible X))]
    exact MeasurableSet.empty

def obstruction (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) :=
  admissible g n A (m + 1) \ admissible g n A m

theorem measurable_obstruction (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) :
    MeasurableSet (obstruction g n A m) :=
  (measurable_admissible g n A (m + 1)).diff (measurable_admissible g n A m)

theorem obstruction_iff {X : actualWPModuli g n A} (m : ℕ) :
    X ∈ obstruction g n A m ↔ X ∈ admissible g n A (m + 1) ∧
      let U := actualWPPeripheral g n (wpSlice_admissible X).1
      ∃ i, 0 < A i ∧ ∃ c : Cycle U, cycleLength (marking g n A X) c ≤ A i ∧
        projection U m c.val = projection U m (boundary U i).val ∧
        projection U (m + 1) c.val ≠ projection U (m + 1) (boundary U i).val := by
  let U := actualWPPeripheral g n (wpSlice_admissible X).1
  constructor
  · rintro ⟨hg, hn⟩
    change ¬ good m (marking g n A X) at hn
    unfold good at hn
    push Not at hn
    obtain ⟨i, hi, c, he, hc, hne⟩ := hn
    exact ⟨hg, i, hi, c, hc, he, fun h => hne (hg i hi c h hc)⟩
  · rintro ⟨hg, i, hi, c, hc, he, hne⟩
    exact ⟨hg, fun h => hne (congrArg (fun c : Cycle U => projection U (m + 1) c.val)
      (h i hi c he hc))⟩

def volume (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) : ℝ :=
  (actualWPModuliMeasure g n A (admissible g n A m)).toReal

def defect (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) : ℝ :=
  (actualWPModuliMeasure g n A (obstruction g n A m)).toReal

theorem defect_nonneg (g n : ℕ) (A : Fin n → ℝ) (m : ℕ) : 0 ≤ defect g n A m :=
  ENNReal.toReal_nonneg

open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

lemma full_finite (hs : Stable g n) (hA : ∀ i, 0 ≤ A i) (S : Set (actualWPModuli g n A)) :
    actualWPModuliMeasure g n A S ≠ ∞ := by
    exact ne_top_of_le_ne_top (jointGeometry.finite_volume g n A hs hA)
      (measure_mono (subset_univ S))

lemma volume_step (hs : Stable g n) (hA : ∀ i, 0 ≤ A i) (m : ℕ) :
    volume g n A m + defect g n A m = volume g n A (m + 1) := by
  rw [volume, volume, defect, obstruction, ← ENNReal.toReal_add (full_finite hs hA _)
    (full_finite hs hA _), measure_add_sdiff (measurable_admissible g n A m).nullMeasurableSet,
    union_eq_self_of_subset_left (admissible_mono g n A (Nat.le_succ m))]

lemma volume_mono (hs : Stable g n) (hA : ∀ i, 0 ≤ A i) :
    Monotone (volume g n A) := by
  apply monotone_nat_of_le_succ
  intro m
  rw [← volume_step hs hA m]
  exact le_add_of_nonneg_right (defect_nonneg g n A m)

lemma volume_cast {r : ℕ} (h : r = n) (A : Fin n → ℝ) (m : ℕ) :
    volume g r (A ∘ Fin.cast h) m = volume g n A m := by
  subst r
  rfl

lemma append_nonneg (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ) :
    ∀ i, 0 ≤ Fin.append L (fun _ : Fin k => 0) i := by
  intro i
  refine Fin.addCases (m := p) (n := k) ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact hL j
  · intro j
    rw [Fin.append_right]

lemma volume_reclassified (L : Fin p → ℝ) (k : ℕ) (m : ℕ) :
    volume g (p + 1 + k) (Fin.append (Fin.append L (fun _ : Fin 1 => 0))
      (fun _ : Fin k => 0)) m =
    volume g (p + (k + 1)) (Fin.append L (fun _ : Fin (k + 1) => 0)) m := by
  rw [Fin.append_assoc, volume_cast]
  have hz : Fin.append (fun _ : Fin 1 => (0 : ℝ)) (fun _ : Fin k => 0) =
      fun _ => 0 := by
    funext i
    refine Fin.addCases (m := 1) (n := k) ?_ ?_ i <;> intro j <;> simp
  rw [hz]
  have he (a b : ℕ) (h : a = b) : volume g (p + a)
      (Fin.append L (fun _ : Fin a => 0)) m =
      volume g (p + b) (Fin.append L (fun _ : Fin b => 0)) m := by
    subst b
    rfl
  exact he (1 + k) (k + 1) (by omega)

open TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

theorem region_eq (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ) :
    jointTightRegions.region g p k L (fun _ => 0) =
      admissible g (p + k) (Fin.append L (fun _ : Fin k => 0)) p := by
  let A := Fin.append L (fun _ : Fin k => 0)
  ext X
  let h := wpSlice_admissible X
  let U := actualWPPeripheral g (p + k) h.1
  let x := marking g (p + k) A X
  change (∀ i : Fin p, ∀ c : Cycle U, cappedWord (p := p) (k := k) U c.val =
    cappedWord (p := p) (k := k) U (boundary U (Fin.castAdd k i)).val →
    cycleLength x c ≤ L i → c = boundary U (Fin.castAdd k i)) ↔ good p x
  constructor
  · intro hgood i hi c he hc
    induction i using Fin.addCases with
    | left i =>
      refine hgood i c ((projection_eq_capped U _ _).mp he) ?_
      simpa only [A, Fin.append_left] using hc
    | right i => simp only [A, Fin.append_right, lt_self_iff_false] at hi
  · intro hgood i c he hc
    by_cases hi : 0 < L i
    · apply hgood (Fin.castAdd k i) (by simpa only [A, Fin.append_left])
      · exact (projection_eq_capped U _ _).mpr he
      · simpa only [A, Fin.append_left] using hc
    · exact zero_protected_unique U (actualWPPeripheral g p hs) (actualWPPants g (p + k) h.1)
        (actualWPPants g p hs) h.2 x i c he (hc.trans (le_of_not_gt hi))

theorem tight_eq_volume (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ) :
    tightVolume jointTightRegions g p k L (fun _ => 0) =
      volume g (p + k) (Fin.append L (fun _ : Fin k => 0)) p := by
  rw [tightVolume, region_eq hs]
  rfl

theorem tight_step (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ) :
    tightVolume jointTightRegions g p (k + 1) L (fun _ => 0) +
      defect g (p + (k + 1)) (Fin.append L (fun _ : Fin (k + 1) => 0)) p =
        tightVolume jointTightRegions g (p + 1) k (Fin.append L (fun _ : Fin 1 => 0))
          (fun _ => 0) := by
  have hs' : Stable g (p + 1) := by unfold Stable at *; omega
  have hs'' : Stable g (p + (k + 1)) := by unfold Stable at *; omega
  rw [tight_eq_volume hs, tight_eq_volume hs', volume_reclassified,
    volume_step hs'' (append_nonneg L hL _) p]

theorem tight_mono (hs : Stable g p) (L : Fin p → ℝ) (hL : ∀ i, 0 ≤ L i) (k : ℕ) :
    tightVolume jointTightRegions g p (k + 1) L (fun _ => 0) ≤
      tightVolume jointTightRegions g (p + 1) k (Fin.append L (fun _ : Fin 1 => 0))
        (fun _ => 0) := by
  rw [← tight_step hs L hL k]
  exact le_add_of_nonneg_right (defect_nonneg _ _ _ _)

lemma shifted_equiv (P : PsiTheory) (g n : ℕ) (L : Fin n → ℝ)
    (e : Equiv.Perm (Fin n)) (Y : ℝ) :
    tightShiftedPolynomial P g n Y (L ∘ e) = tightShiftedPolynomial P g n Y L := by
  classical
  unfold tightShiftedPolynomial
  apply Finset.sum_bij (fun d _ => d ∘ e.symm)
  · intro d hd
    rw [mem_degreeTuples_iff] at hd ⊢
    simpa only [Function.comp_def, Equiv.sum_comp e.symm d] using hd
  · intro d _ d' _ he
    funext i
    have hi := congrFun he (e i)
    simpa only [Function.comp_def, e.symm_apply_apply] using hi
  · intro d hd
    refine ⟨d ∘ e, ?_, ?_⟩
    · rw [mem_degreeTuples_iff] at hd ⊢
      simpa only [Function.comp_def, Equiv.sum_comp e d] using hd
    · ext i
      simp
  · intro d _
    rw [← shifted_perm P g (Equiv.Perm.ofFn_comp_perm e.symm d)]
    congr 1
    symm
    convert Equiv.prod_comp e.symm (fun i => (L ∘ e) i ^ (2 * d i) /
      ((2 * Real.pi ^ 2) ^ (d i) * ((2 * d i + 1).factorial : ℝ))) using 1
    simp

lemma shifted_reindex (P : PsiTheory) (g n m : ℕ) (L : Fin m → ℝ)
    (e : Fin n ≃ Fin m) (Y : ℝ) :
    tightShiftedPolynomial P g n Y (L ∘ e) = tightShiftedPolynomial P g m Y L := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst m
  exact shifted_equiv P g n L e Y

open WP.TightMoments.StringFlow
open Finset

lemma physical_equiv (P : PsiTheory) (g k n m : ℕ) (L : Fin m → ℝ)
    (e : Fin n ≃ Fin m) : physical P g k (L ∘ e) = physical P g k L := by
  have h : n = m := by simpa using Fintype.card_congr e
  subst m
  unfold physical
  congr 1
  apply congrArg (jet k)
  funext x
  rw [egf, egf, flow_zero, flow_zero, shifted_reindex P g n n L e]

lemma physical_suffix (P : PsiTheory) (g k p : ℕ) (L : Fin p → ℝ) :
    physical P g k (Fin.append (fun _ : Fin 1 => 0) L) =
      physical P g k (Fin.append L (fun _ : Fin 1 => 0)) := by
  let Z := fun _ : Fin 1 => (0 : ℝ)
  have he : Fin.append L Z ∘ (finAddFlip : Fin (1 + p) ≃ Fin (p + 1)) = Fin.append Z L := by
    ext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp
  change physical P g k (Fin.append Z L) = _
  rw [← he]
  exact physical_equiv P g k (1 + p) (p + 1) _ finAddFlip

def ObstructionIntegral (g p k : ℕ) (L : Fin p → ℝ) : Prop :=
  defect g (p + (k + 1)) (Fin.append L (fun _ : Fin (k + 1) => 0)) p =
    ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * volumeModel jointTheory 0 (j + 3) *
      (∑ i, ∫ t in 0..L i, t * tightVolume jointTightRegions g p (k - j)
        (Function.update L i t) (fun _ => 0))

def ObstructionIntegralsThrough (g N : ℕ) : Prop :=
  ∀ p k : ℕ, p + k + 1 ≤ N → Stable g p → ∀ L : Fin p → ℝ, (∀ i, 0 ≤ L i) →
    (∃ i, 0 < L i) → ObstructionIntegral g p k L

lemma suffix_pos (L : Fin p → ℝ) (hp : ∃ i, 0 < L i) :
    ∃ i, 0 < Fin.append L (fun _ : Fin 1 => 0) i := by
  obtain ⟨i, hi⟩ := hp
  refine ⟨Fin.castAdd 1 i, ?_⟩
  rwa [Fin.append_left]

theorem from_obstruction_integrals {N : ℕ} (hc : ObstructionIntegralsThrough g N)
    (k : ℕ) (hk : p + k ≤ N) (hs : Stable g p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hp : ∃ i, 0 < L i) :
    tightVolume jointTightRegions g p k L (fun _ => 0) = physical jointTheory g k L := by
  induction k using Nat.strong_induction_on generalizing p with
  | h k ih =>
    cases k with
    | zero =>
      rw [joint_unfilled_volume, physical_zero]
      exact Geometry.wpVolume_eq_boundaryVolumeModel jointTheory jointGeometry g p L hs hL
    | succ k =>
      have he := hc p k (by omega) hs L hL hp
      unfold ObstructionIntegral at he
      rw [eq_sub_of_add_eq (tight_step hs L hL k), he, physical_succ jointTheory g k hs,
        physical_suffix, ih k (by omega) (by omega : p + 1 + k ≤ N)
          (by unfold Stable at *; omega) _ (append_nonneg L hL 1) (suffix_pos L hp)]
      congr 1
      apply sum_congr rfl
      intro j _
      congr 1
      apply sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_of_le (hL i), intervalIntegral.integral_of_le (hL i)]
      apply setIntegral_congr_fun measurableSet_Ioc
      intro t ht
      dsimp only
      rw [ih (k - j) (by omega) (by omega : p + (k - j) ≤ N) hs _
        (replace_nonneg L hL i t ht.1.le) ⟨i, by rw [Function.update_self]; exact ht.1⟩]

theorem joint_insertion_of_obstructions (hs : Stable g p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hc : ∀ N, ObstructionIntegralsThrough g N)
    (Y : ℝ) (hY : Y ∈ Ico 0 y₀) :
    tightGeneratingFunction jointTightRegions g p L (XR Y) =
      tightShiftedPolynomial jointTheory g p Y L := by
  apply joint_insertion_of_nonzero_coefficients g p hs L hL _ Y hY
  intro hp k _
  rw [from_obstruction_integrals (hc _) k le_rfl hs L hL hp, physical_coefficient]
  field_simp

/-- A new competitor cannot be any labelled boundary. It comes from a
simple interior axis and has strictly positive physical length. -/
theorem obstruction_interior (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ)
    (X : actualWPModuli g (p + (k + 1)) (Fin.append L (fun _ => 0)))
    (hX : X ∈ obstruction g (p + (k + 1)) (Fin.append L (fun _ => 0)) p) :
    let U := actualWPPeripheral g (p + (k + 1)) (wpSlice_admissible X).1
    let x := marking g (p + (k + 1)) (Fin.append L (fun _ => 0)) X
    ∃ i : Fin p, ∃ c : Cycle U,
      cycleLength x c ∈ Ioc 0 (L i) ∧ (¬ ∃ j, boundary U j = c) ∧
      projection U p c.val = projection U p (boundary U (Fin.castAdd (k + 1) i)).val ∧
      projection U (p + 1) c.val ≠
        projection U (p + 1) (boundary U (Fin.castAdd (k + 1) i)).val := by
  let A := Fin.append L (fun _ : Fin (k + 1) => 0)
  let U := actualWPPeripheral g (p + (k + 1)) (wpSlice_admissible X).1
  let x := marking g (p + (k + 1)) A X
  obtain ⟨_, i, hi, c, hc, he, hn⟩ := (obstruction_iff p).mp hX
  induction i using Fin.addCases with
  | left i =>
    have hnb : ¬ ∃ j, boundary U j = c := by
      rintro ⟨j, rfl⟩
      have hj := distinct_protected U (actualWPPeripheral g p hs)
        (actualWPPants g (p + (k + 1)) (wpSlice_admissible X).1)
        (actualWPPants g p hs) i j ((projection_eq_capped U _ _).mp he)
      exact hn (by rw [hj])
    exact ⟨i, c, ⟨cycleLength_interior_pos x c hnb, by
      simpa only [Fin.append_left] using hc⟩, hnb, he, hn⟩
  | right i => simp only [Fin.append_right, lt_self_iff_false] at hi

end WP.V5.GenuineChildCut.CuspDefect

end
