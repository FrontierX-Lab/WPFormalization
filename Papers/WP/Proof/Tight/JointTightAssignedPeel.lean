import Papers.WP.Proof.Tight.JointCuspPaint

/-! Dihedral tests for a prescribed interior curve. Once the selected edge
separates, deleting it loses at most one unit of weight on each side.
Deleting the last surviving flag at a vertex does not increase that loss. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightAssignedPeel
open Set Function WP.External PantsHolonomy PantsVertex PrunedWeights

variable {n k : ℕ} (A : MulticurveCutData n k) (w : Fin n ⊕ Fin k → ℕ)
    (S : Finset (Fin n ⊕ Fin k))

def toll (x : Fin n ⊕ Fin k) : ℕ := if x ∈ S then w x else 0

def impulse (x y : Fin n ⊕ Fin k) : ℕ := if y = x then w x else 0

theorem insert_toll (x : Fin n ⊕ Fin k) (hx : x ∉ S)
    (U : Finset (Fin A.components)) :
    (∑ v ∈ U, around A (toll w (insert x S)) v) =
      (∑ v ∈ U, around A (toll w S) v) + ∑ v ∈ U, around A (impulse w x) v := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold around
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : index A v a = x
  · simp [toll, impulse, h, hx]
  simp [toll, impulse, h]

theorem flag (i : Fin n) (U : Finset (Fin A.components)) :
    (∑ v ∈ U, around A (impulse w (.inl i)) v) =
      if A.cuspVertex i ∈ U then w (.inl i) else 0 := by
  rw [incidences]
  simp only [impulse, Sum.inl.injEq, reduceCtorEq, ite_false, ite_self,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  simp

theorem edge (e : Fin k) (U : Finset (Fin A.components)) :
    (∑ v ∈ U, around A (impulse w (.inr e)) v) =
      (if A.edgeVertex (e, 0) ∈ U then w (.inr e) else 0) +
      (if A.edgeVertex (e, 1) ∈ U then w (.inr e) else 0) := by
  rw [incidences]
  simp only [impulse, Sum.inr.injEq, reduceCtorEq, ite_false, ite_self,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single e]
  · simp [Fin.sum_univ_two]
  · intro j _ hj
    simp [hj]
  simp

theorem bound (x : Fin n ⊕ Fin k) (U : Finset (Fin A.components)) :
    (∑ v ∈ U, around A (impulse w x) v) ≤ 2 * w x := by
  cases x with
  | inl i => rw [flag]; split <;> omega
  | inr e => rw [edge]; split_ifs <;> omega

theorem saturated (v : Fin A.components) (a : A.Boundary v)
    (ha : ∀ y, y ≠ a → index A v y ∈ S) :
    around A (toll w (insert (index A v a) S)) v = around A w v := by
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b = a
  · simp [toll, h]
  simp [toll, ha b h]

variable {d : ℕ} (f : Fin A.components → Fin d)

def Keeps (U : Finset (Fin A.components)) : Prop :=
  (∀ v (a : A.Boundary v), index A v a ∉ S → v ∈ U) ∧
  ∀ t : Fin d, (∑ v ∈ U.filter (fun v => f v = t), around A (toll w S) v) ≤ 1

theorem same_side (e : Fin k)
    (hs : ∀ i, i ≠ e → f (A.edgeVertex (i, 0)) = f (A.edgeVertex (i, 1)))
    (v : Fin A.components) (a : A.Boundary v) (ha : index A v a ≠ .inr e)
    (U : Finset (Fin A.components)) (t : Fin d) (ht : f v ≠ t) :
    (∑ u ∈ U.filter (fun u => f u = t), around A (impulse w (index A v a)) u) = 0 := by
  rcases a with ⟨i, rfl⟩|⟨⟨i, s⟩, rfl⟩
  · change (∑ u ∈ U.filter (fun u => f u = t), around A (impulse w (.inl i)) u) = 0
    rw [flag]
    simp [ht]
  have hh := hs i (fun h => ha (congrArg Sum.inr h))
  change (∑ u ∈ U.filter (fun u => f u = t), around A (impulse w (.inr i)) u) = 0
  rw [edge]
  have h₀ : f (A.edgeVertex (i, 0)) ≠ t := by
    fin_cases s
    · exact ht
    exact fun h => ht (hh.symm.trans h)
  have h₁ : f (A.edgeVertex (i, 1)) ≠ t := fun h => h₀ (hh.trans h)
  simp [h₀, h₁]

variable {U : Finset (Fin A.components)}
    (hw : Triangle A w) (hU : Keeps A w S f U)
    (v : Fin A.components) (a : A.Boundary v)
    (hx : index A v a ∉ S) (ha : ∀ y, y ≠ a → index A v y ∈ S)

include hw hU hx ha in
theorem singleton (i : Fin n) (hi : index A v a = .inl i) : w (.inl i) ≤ 1 := by
  let V := U.filter (fun v' => f v' = f v)
  have hv : v ∈ V := Finset.mem_filter.mpr ⟨hU.1 v a hx, rfl⟩
  have hs := insert_toll A w S _ hx V
  have he := saturated A w S v a ha
  have hl := Finset.single_le_sum
    (f := around A (toll w (insert (index A v a) S))) (fun _ _ => Nat.zero_le _) hv
  rw [he, hs, hi, flag] at hl
  have hc := hw v a
  rw [hi] at hc
  have ht : (∑ u ∈ V, around A (toll w S) u) ≤ 1 := hU.2 (f v)
  split at hl <;> omega

include hw hU hx ha in
theorem erase (e : Fin k) (he : Sum.inr e ∈ S)
    (hs : ∀ i, i ≠ e → f (A.edgeVertex (i, 0)) = f (A.edgeVertex (i, 1))) :
    Keeps A w (insert (index A v a) S) f (U.erase v) := by
  constructor
  · intro u b hb
    refine Finset.mem_erase.mpr ⟨?_, hU.1 u b (fun h => hb (Finset.mem_insert_of_mem h))⟩
    rintro rfl
    by_cases h : b = a
    · exact hb (by simp [h])
    exact hb (Finset.mem_insert_of_mem (ha b h))
  intro t
  rw [Finset.filter_erase]
  let V := U.filter (fun v' => f v' = t)
  have hu : (∑ u ∈ V, around A (toll w S) u) ≤ 1 := hU.2 t
  have hi := insert_toll A w S _ hx V
  change (∑ u ∈ V.erase v, around A (toll w (insert (index A v a) S)) u) ≤ 1
  by_cases ht : f v = t
  · have hv : v ∈ V := Finset.mem_filter.mpr ⟨hU.1 v a hx, ht⟩
    have heq := Finset.sum_erase_add V (around A (toll w (insert (index A v a) S))) hv
    rw [saturated A w S v a ha, hi] at heq
    have h₁ := hw v a
    have h₂ := bound A w (index A v a) V
    omega
  apply le_trans (Finset.sum_le_sum_of_subset (Finset.erase_subset v V))
  have h₁ := same_side A w f e hs v a (fun h => hx (h.symm ▸ he)) U t ht
  rw [hi, show (∑ u ∈ V, around A (impulse w (index A v a)) u) = 0 from h₁, add_zero]
  exact hu

omit hx ha hU in
include hw in
theorem select (ht : ∀ i, A.boundaryCount i = 3)
    (e : Fin k) (he : w (.inr e) = 1)
    (hf : f (A.edgeVertex (e, 0)) ≠ f (A.edgeVertex (e, 1)))
    (hs : ∀ i, i ≠ e → f (A.edgeVertex (i, 0)) = f (A.edgeVertex (i, 1))) :
    ∃ K : Fin n ⊕ Fin k → Prop, (∀ i, Valid (K ∘ index A i)) ∧ K (.inr e) ∧
      (∀ i, w (.inl i) = 0 → K (.inl i)) ∧ (∀ i, w (.inl i) = 2 → ¬ K (.inl i)) := by
  classical
  let I := insert (Sum.inr e) (Finset.univ.filter (fun x => w x = 0))
  have hi : toll w I = impulse w (.inr e) := by
    funext x
    by_cases h : x = .inr e
    · simp [h, toll, impulse, I]
    simp [toll, impulse, I, h]
  let F := Finset.univ.filter fun s : Finset (Fin n ⊕ Fin k) =>
    I ⊆ s ∧ (∀ i, w (.inl i) = 2 → Sum.inl i ∉ s) ∧ ∃ U, Keeps A w s f U
  have hI : I ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, ?_,
      Finset.univ, fun _ _ _ => Finset.mem_univ _, ?_⟩
    · intro i h
      simp [I, h]
    intro t
    rw [hi, edge, he]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with h₀ h₁
    · exact (hf (h₀.trans h₁.symm)).elim
    all_goals omega
  obtain ⟨s, hmem, hmax⟩ := Finset.exists_max_image F Finset.card ⟨I, hI⟩
  obtain ⟨h₀, h₂, U, hu⟩ := (Finset.mem_filter.mp hmem).2
  have hse : Sum.inr e ∈ s := h₀ (by simp [I])
  refine ⟨fun x => x ∈ s, ?_, hse, fun i h => h₀ (by simp [I,h]), h₂⟩
  intro r x y hxy hx hy z
  change index A r x ∈ s at hx
  change index A r y ∈ s at hy
  change index A r z ∈ s
  by_contra hz
  have hall (b : A.Boundary r) (hb : b ≠ z) : index A r b ∈ s := by
    by_cases h : x = b
    · exact h ▸ hx
    by_cases h' : y = b
    · exact h' ▸ hy
    exact (hb (trivalent (α := A.Boundary r) (ht r) x y b z hxy h
      (fun h => hz (h ▸ hx)) h' (fun h => hz (h ▸ hy)))).elim
  have hi' : insert (index A r z) s ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => Finset.mem_insert_of_mem (h₀ h),
      ?_, U.erase r, erase A w s f hw hu r z hz hall e hse hs⟩
    intro i h
    rw [Finset.mem_insert]
    rintro (h'|h')
    · have hl := singleton A w s f hw hu r z hz hall i h'.symm
      omega
    exact h₂ i h h'
  have hle := hmax _ hi'
  rw [Finset.card_insert_of_notMem hz] at hle
  omega

open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)
open PantsPruning PantsCollapse WP.V5.Local.Statements WP.V5.Local.BasedCarrier

section Test
variable {R : CofiniteSurfaceGroup} {g : ℕ} (P : PeripheralSystem R.val n)
    (m : ℕ) (x : Deck R.val)

def price (a : Deck R.val) : ℕ := by
  classical
  exact if word P m a = word P m 1 then 0 else if word P m a = word P m x then 1 else 2

theorem congr_price {a b} (h : word P m a = word P m b) : price P m x a = price P m x b := by
  unfold price
  split_ifs <;> grind

theorem relation {a b c : Deck R.val} (h : a * b * c = 1) :
    price P m x a ≤ price P m x b + price P m x c := by
  have he : word P m a = word P m (b * c) := by
    have ha : a = (b * c)⁻¹ := eq_inv_of_mul_eq_one_left (by rwa [← mul_assoc])
    rw [ha, word_inv]
  by_cases hb : word P m b = word P m 1
  · rw [congr_price P m x (he.trans (zero_left P m hb))]
    omega
  by_cases hc : word P m c = word P m 1
  · rw [congr_price P m x (he.trans (zero_right P m hc))]
    omega
  simp only [price, ite_eq_right hb, ite_eq_right hc]
  split_ifs <;> omega

theorem local_price {a b c : Deck R.val} (h : PantsWords a b c) :
    price P m x a ≤ price P m x b + price P m x c := by
  obtain ⟨u, v, t, h, ha, hb, hc⟩ := h
  have h₁ : word P m a = word P m u := Quot.sound (Or.inl ha)
  have h₂ : word P m b = word P m v := Quot.sound (Or.inl hb)
  have h₃ : word P m c = word P m t := Quot.sound (Or.inl hc)
  rw [congr_price P m x h₁, congr_price P m x h₂, congr_price P m x h₃]
  exact relation P m x h

theorem split_edge {ι : Fin 1 ↪ Fin k} {E : MulticurveCutData n 1}
    (G : A.Gluing ι E) (ht : ∀ v, A.boundaryCount v = 3)
    (he : closed A (fun _ => True) (.inr (ι 0))) :
    G.vertexMap (A.edgeVertex (ι 0, 0)) ≠ G.vertexMap (A.edgeVertex (ι 0, 1)) := by
  have hl := separates A _ G ht he
  unfold target source at hl
  generalize out A (fun _ => True) (ι 0) = a at hl
  fin_cases a
  · exact hl.symm
  exact hl

set_option maxHeartbeats 2600000 in
-- Compare the full pants cut and the single selected cuff in the same native lift.
theorem distinguish (D : ReferencePants R P g) (y : ActualSimpleOriginalCurve R.val)
    (hn : word P m y.val.deck ≠ word P m 1)
    (hs : ∀ i : Fin n, i.val < m → word P m (P.generator i) ≠ word P m 1)
    (hd : ∀ i : Fin n, i.val < m → word P m y.val.deck ≠ word P m (P.generator i)) :
    ∃ q : Prop, ∃ φ : Deck R.val →* D3,
      (∀ i : Fin n, IsConj (φ (P.generator i)) (code (q ∨ m ≤ i.val))) ∧
      (φ y.val.deck = 1 ↔ ¬ q) := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let b := fun _ : Fin 1 => y.val
  have hb : IsSimpleCut R.val b :=
    ⟨fun _ => y.property, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have ht := actual_original_simple_cut_rank_le_pants_dimension l D b hb
  let ι := Fin.castLEEmb ht
  obtain ⟨T, _, hc⟩ := exists_actual_reference_pants_extending_simple_cut R l P D b hb ι
  let K := actualReferencePantsCut R l P T
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  let Z := cutData l.group K.classes K.injective K.simple K.disjoint hf β
  let u := nativeReferencePSLAxis R.val l ∘ K.classes
  have hy : pslConjugateOrInverse (u (ι 0)).deck y.val.deck := by
    unfold u
    rw [comp_apply, show K.classes (ι 0) = _ from hc 0]
    exact (referenceWordClass_eq_iff _ _).mp (original_referenceWordClass_native_axis R.val l y.val)
  have hy' (φ : Deck R.val →* D3) : φ (u (ι 0)).deck = 1 ↔ φ y.val.deck = 1 :=
    ⟨PantsLeaf.conjugate φ hy, PantsLeaf.conjugate φ (pslConjugateOrInverse_equivalence.symm hy)⟩
  let z := fun _ : Fin n => True
  by_cases he : closed Z z (.inr (ι 0))
  · let M := nativeOrderedCutGluing l.group K.classes K.injective K.simple K.disjoint hf β ι
    let w := price P m y.val.deck ∘ labels P u
    have hw : Triangle Z w := by
      intro c a
      exact three (α := Z.Boundary c) (hT c).2 (fun t => w (index Z c t))
        (fun i j v hij hiv hjv => local_price P m y.val.deck
          (chamber R l K.classes K.injective K.simple K.disjoint hf P c
            (hT c).1 (hT c).2 i j v hij hiv hjv)) a
    have h₁ : w (.inr (ι 0)) = 1 := by
      have hu : word P m (u (ι 0)).deck = word P m y.val.deck := Quot.sound (Or.inl hy)
      change price P m y.val.deck (u (ι 0)).deck = 1
      rw [congr_price P m y.val.deck hu]
      simp [price, hn]
    have h₀ := fun c => (hT c).2
    obtain ⟨L, hL, hkill, hfree, hlive⟩ := select Z w M.vertexMap hw h₀ (ι 0) h₁
      (split_edge Z M h₀ he) (fun i hi => M.deleted_same_vertex i (by
        rintro ⟨t,rfl⟩
        exact hi (congrArg ι (Subsingleton.elim _ _))))
    obtain ⟨φ, hφ⟩ := CuspPaint.paint R l K.classes K.injective K.simple K.disjoint hf P hT L hL
    refine ⟨False, φ, ?_, iff_of_true ((hy' φ).mp ((CuspPaint.detects (hφ (.inr (ι 0)))).mpr
      hkill)) not_false⟩
    intro i
    have hi : L (.inl i) = (False ∨ m ≤ i.val) := by
      apply propext
      rw [false_or]
      constructor
      · intro h
        by_contra! lt
        apply hlive i _ h
        change price P m y.val.deck (P.generator i) = 2
        simp [price, hs i lt, Ne.symm (hd i lt)]
      intro h
      apply hfree
      have hf' : word P m (P.generator i) = word P m 1 :=
        (word_one _ _ _).mpr (Subgroup.subset_normalClosure ⟨i, h, rfl⟩)
      change price P m y.val.deck (P.generator i) = 0
      simp [price, hf']
    rw [← hi]
    exact hφ (.inl i)
  obtain ⟨φ, hφ⟩ := CuspPaint.paint R l K.classes K.injective K.simple K.disjoint hf P hT
    (closed Z z) (valid Z z)
  refine ⟨True, φ, fun i => ?_, ?_⟩
  · rw [← show closed Z z (.inl i) = (True ∨ m ≤ i.val) from
      propext (iff_of_true (initial Z z trivial) (Or.inl trivial))]
    exact hφ (.inl i)
  exact iff_of_false (fun h => he ((CuspPaint.detects (hφ (.inr (ι 0)))).mp ((hy' φ).mpr h)))
    (fun h => h trivial)

end Test
end WP.V5.GenuineChildCut.TightAssignedPeel
end
