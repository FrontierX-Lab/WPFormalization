import Papers.WP.Proof.Tight.JointCuspAxisTest

/-! On the sphere with three protected ends, every simple axis projects either
to a protected end or to the trivial filled word. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspTrio

open Set Function WP.External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.V5.Local.Statements WP.V5.Local.WordMinimum
open PantsVertex PantsPruning PrunedWeights

variable {n p k g : ℕ} {R : CofiniteSurfaceGroup}
open PantsTree CuspPartition Protected

open PantsLeaf

theorem choose (a : Fin 3 → Fin 2) : ∃ s i, ∀ j, a j = s → j = i := by
  revert a
  decide

theorem sparse (E : MulticurveCutData (3 + k) 1)
    (hc : E.ConnectedWithin Finset.univ)
    (he : (∑ c, E.genus c) + 1 + 1 = 0 + E.components) :
    ∃ (s : Fin 2) (i : Fin 3), E.edgeVertex (0, s.rev) ≠ E.edgeVertex (0, s) ∧
      E.genus (E.edgeVertex (0, s)) = 0 ∧ ∀ j, E.cuspVertex j = E.edgeVertex (0, s) →
        j = Fin.castAdd k i ∨ 3 ≤ j.val := by
  let f := fun s => E.edgeVertex (0, s)
  have hf : Surjective f := singleton_cover hc
  have hc' : E.components ≤ 2 := by
    simpa using Fintype.card_le_of_surjective f hf
  have hh : E.components = 2 := by omega
  have hi : Injective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hf, by simp [hh]⟩ |>.1
  choose a ha using fun j : Fin 3 => hf (E.cuspVertex (Fin.castAdd k j))
  obtain ⟨s, i, h⟩ := choose a
  refine ⟨s, i, hi.ne (by fin_cases s <;> decide), ?_, ?_⟩
  · have hl : E.genus (E.edgeVertex (0, s)) ≤ ∑ c, E.genus c :=
      Finset.single_le_sum (f := E.genus) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    omega
  intro j
  induction j using Fin.addCases with
  | left j =>
    intro hj
    exact Or.inl (congrArg (Fin.castAdd k) (h j (hi ((ha j).trans hj))))
  | right j =>
    intro _
    exact Or.inr (Nat.le_add_right _ _)

section Cost
variable {r : ℕ} {A : MulticurveCutData n r} {E : MulticurveCutData n 1}
  {ι : Fin 1 ↪ Fin r} (G : A.Gluing ι E)
  (P : PeripheralSystem R.val n) (f : Fin r → PSLAxis R.val) (i : Fin n)

include G in
theorem single (s : Fin 2) (hs : E.edgeVertex (0, s.rev) ≠ E.edgeVertex (0, s))
    (hg : ∀ c, A.genus c = 0) (hv : E.genus (E.edgeVertex (0, s)) = 0)
    (h : ∀ j, E.cuspVertex j = E.edgeVertex (0, s) → j = i ∨ 3 ≤ j.val)
    (ht : Triangle A (cost P 3 i ∘ labels P f)) :
    word P 3 (f (ι 0)).deck = word P 3 1 ∨
      word P 3 (f (ι 0)).deck = word P 3 (P.generator i) := by
  let w := cost P 3 i ∘ labels P f
  let v := E.edgeVertex (0, s)
  let a := if G.flip 0 then s.rev else s
  have he := slots G v s rfl hs w
  have h₀ : (∑ j, if E.cuspVertex j = v then w (.inl j) else 0) ≤ 1 := by
    rw [Finset.sum_eq_single i]
    · split
      · change cost P 3 i (P.generator i) ≤ 1
        simp only [cost]
        split <;> decide
      exact Nat.zero_le _
    · intro j _ hj
      split
      · exact PrunedWeights.free P 3 i j ((h j ‹_›).resolve_left hj)
      rfl
    exact fun h => (h (Finset.mem_univ i)).elim
  have h₁ := rooted G v hg hv w ht _ (root_in G v s rfl)
    (.inr ⟨(ι 0, a), rfl⟩)
  rw [he] at h₁
  simp only [index, Sum.elim_inr] at h₁
  have h₂ : w (.inr (ι 0)) ≤ 1 := by omega
  change cost P 3 i (f (ι 0)).deck ≤ 1 at h₂
  unfold cost at h₂
  split_ifs at h₂ <;> grind

end Cost
variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (P : PeripheralSystem R.val (3 + k)) (D : ReferencePants R P 0)

set_option maxHeartbeats 2000000 in
-- Keep the labelled cut and its corresponding full trivalent extension together.
include D l in
theorem classify (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b) :
    word P 3 (b 0).deck = word P 3 1 ∨
    ∃ i : Fin 3, word P 3 (b 0).deck = word P 3 (P.generator (Fin.castAdd k i)) := by
  have ht := actual_original_simple_cut_rank_le_pants_dimension l D b hb
  let ι := Fin.castLEEmb ht
  obtain ⟨T, _, hc⟩ := exists_actual_reference_pants_extending_simple_cut R l P D b hb ι
  let K := actualReferencePantsCut R l P T
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  let A := cutData l.group K.classes K.injective K.simple K.disjoint hf β
  let f := nativeReferencePSLAxis R.val l ∘ K.classes
  have he (t) : word P t (f (ι 0)).deck = word P t (b 0).deck := by
    apply Quot.sound
    left
    unfold f
    rw [comp_apply, show K.classes (ι 0) = _ from hc 0]
    exact (referenceWordClass_eq_iff _ _).mp (original_referenceWordClass_native_axis R.val l (b 0))
  let M := nativeOrderedCutGluing l.group K.classes K.injective K.simple K.disjoint hf β ι
  let J := K.injective.comp ι.injective
  let H := fun a b h => K.disjoint (ι a) (ι b) (ι.injective.ne h)
  have hB : diagram l P b hb =
      cutData l.group (K.classes ∘ ι) J (fun a => K.simple (ι a)) H hf β := by
    have hκ : K.classes ∘ ι = prescribedNativeTuple R.val l b := funext hc
    unfold diagram
    congr 1
    · exact hκ.symm
    all_goals exact proof_irrel_heq _ _
  let hs := prescribedNativeTuple_simple_disjoint R.val l b hb
  have hχ := cut_euler l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2 hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, hg] at hχ
  obtain ⟨s, i, hs', hv, ha⟩ := sparse (diagram l P b hb)
    (cut_connected l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2 hf β) hχ
  rw [hB] at hs' hv ha
  let j := Fin.castAdd k i
  have hw := native R l K.classes K.injective K.simple K.disjoint hf P hT 3 j
  rw [← he 3]
  rcases single M P f j s hs' (fun c => (hT c).1) hv ha hw with h | h
  · exact Or.inl h
  exact Or.inr ⟨i, h⟩

end WP.V5.GenuineChildCut.CuspTrio
end
