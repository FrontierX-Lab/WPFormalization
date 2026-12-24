import Papers.WP.Proof.Tight.JointPantsTree
/-! The complete criterion for capped simple words and newly appearing
competitors. No choices of particular shortest representatives are required. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspCriterion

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

lemma reference_cost (P : PeripheralSystem R.val n) (m : ℕ) (i : Fin n) (a : Deck R.val)
    (h : cost P m i a = cost P m i (P.generator i)) :
    word P m a = word P m (P.generator i) := by
  unfold cost at h
  split_ifs at h <;> grind

section Full

variable {r : ℕ} (A : MulticurveCutData n r) (m : ℕ) (i : Fin n)
    {ι : Fin 1 ↪ Fin r} {E : MulticurveCutData n 1} (G : A.Gluing ι E)
    (P : PeripheralSystem R.val n) (f : Fin r → PSLAxis R.val)
local notation "K" => (fun a : Fin n => a = i ∨ m ≤ a.val)
local notation "v₀" => G.vertexMap (source A K (ι 0))

include G in
theorem forward (hT : ∀ c, A.genus c = 0 ∧ A.boundaryCount c = 3)
    (hE : closed A K (.inr (ι 0)))
    (hw : Triangle A (cost P m i ∘ labels P f))
    (hn : word P m (f (ι 0)).deck ≠ word P m 1) :
    Shore E m i := by
  have ht := fun c => (hT c).2
  have hp := cusp_in_fibre A K G ht hE
  have hh : cost P m i (f (ι 0)).deck ≤
      ∑ a, if E.cuspVertex a = v₀ then cost P m i (P.generator a) else 0 :=
    bound A (cost P m i ∘ labels P f) K G ht hE hw
  have hi := (inherited P m i (fun a => E.cuspVertex a = v₀) _ hh hp hn).1
  let s := if G.flip 0 then (out A K (ι 0)).rev else out A K (ι 0)
  have h₀ : E.edgeVertex (0, s) = v₀ := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, source]
  have h₁ : E.edgeVertex (0, s.rev) = G.vertexMap (target A K (ι 0)) := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, target]
  refine ⟨s, ?_⟩
  rw [h₀, h₁]
  exact ⟨(separates A K G ht hE).symm, planar A K G ht hE (fun c => (hT c).1), hi, hp⟩

include G in
theorem backward (hg : ∀ c, A.genus c = 0) (hw : Triangle A (cost P m i ∘ labels P f))
    (h : Shore E m i) :
    word P m (f (ι 0)).deck = word P m (P.generator i) := by
  obtain ⟨s, hs, hv, hi, hp⟩ := h
  apply reference_cost P m i
  exact balanced G _ s rfl hs.symm hg hv _ hw i hi
    (fun a ha hne => PrunedWeights.free P m i a ((hp a ha).resolve_left hne))

end Full

section Native

variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem R.val n) (D : ReferencePants R P g)

set_option maxHeartbeats 1800000 in
-- The full and coarsened cut have distinct types of vertices and native axes.
include D in
theorem word_iff (m : ℕ) (i : Fin n)
    (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (hn : word P m (P.generator i) ≠ word P m 1) :
    word P m (b 0).deck = word P m (P.generator i) ↔ Shore (diagram l P b hb) m i := by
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
  let S (a : Fin n) := a = i ∨ m ≤ a.val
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
  rw [hB]
  have hw := native R l K.classes K.injective K.simple K.disjoint hf P hT m i
  constructor
  · intro h
    have hE : closed A S (.inr (ι 0)) := by
      obtain ⟨φ, hφ⟩ := realization R l K.classes K.injective K.simple K.disjoint hf P hT
        (closed A S) (valid A S)
      apply (hφ (.inr (ι 0))).mp
      exact CuspPartition.kernel P m i _ ((he m).trans h) φ
        ((hφ (.inl i)).mpr (initial A S (Or.inl rfl)))
        (fun a ha => (hφ (.inl a)).mpr (initial A S (Or.inr ha)))
    exact forward A m i M P f hT hE hw (by rw [he, h]; exact hn)
  intro hh
  exact (he m).symm.trans (backward A m i M P f (fun c => (hT c).1) hw hh)

include D in
theorem new_iff (m : ℕ) (i j : Fin n) (hi : i.val < m) (hj : j.val = m)
    (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (hn : word P m (P.generator i) ≠ word P m 1) :
    (word P m (b 0).deck = word P m (P.generator i) ∧
        word P (m + 1) (b 0).deck ≠ word P (m + 1) (P.generator i)) ↔
      IsPartition (diagram l P b hb) m i j := by
  have hn' : word P (m + 1) (P.generator i) ≠ word P (m + 1) 1 := fun h =>
    hn ((word_one P m _).mpr (Subgroup.normalClosure_mono
      (CuspDefect.freeSet_antitone P (Nat.le_succ m)) ((word_one P (m + 1) _).mp h)))
  rw [partition_iff _ _ _ _ hi hj, word_iff l P D m i b hb hn, ne_eq,
    word_iff l P D (m + 1) i b hb hn']

end Native

theorem criterion (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ)
    (X : actualWPModuli g (p + (k + 1)) (Fin.append L (fun _ => 0))) :
    let U := actualWPPeripheral g (p + (k + 1)) (wpSlice_admissible X).1
    let x := marking g (p + (k + 1)) (Fin.append L (fun _ => 0)) X
    let Q := actualWPReference g (p + (k + 1)) (wpSlice_admissible X).1
    ∀ (l : SL2Lift (Deck Q.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ],
      X ∈ CuspDefect.obstruction g (p + (k + 1)) (Fin.append L (fun _ => 0)) p ↔
        X ∈ CuspDefect.admissible g (p + (k + 1)) (Fin.append L (fun _ => 0)) (p + 1) ∧
        ∃ i : Fin p, ∃ c : Cycle U, cycleLength x c ∈ Ioc 0 (L i) ∧
          ∃ b : Fin 1 → PSLAxis Q.val, ∃ hb : IsSimpleCut Q.val b,
            referenceUnorientedWord (b 0).deck = c.val ∧
            IsPartition (diagram l U b hb) p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0) := by
  intro U x Q l _ _
  constructor
  · intro h
    obtain ⟨i, c, ht, b, hb, hc, he⟩ := obstruction_partition hs L k X h
    exact ⟨h.1, i, c, ht, b, hb, hc, he l⟩
  rintro ⟨h, i, c, ht, b, hb, hc, he⟩
  let D := actualWPPants g (p + (k + 1)) (wpSlice_admissible X).1
  have hn := (new_iff l U D p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0) (by simp)
    (by simp) b hb (protected_nonzero hs U D i)).mpr he
  refine (CuspDefect.obstruction_iff p).mpr ⟨h, Fin.castAdd (k + 1) i, ?_, c, ?_, ?_, ?_⟩
  · rw [Fin.append_left]
    exact ht.1.trans_le ht.2
  · rw [Fin.append_left]
    exact ht.2
  · rw [← hc]
    exact hn.1
  rw [← hc]
  exact hn.2

end WP.V5.GenuineChildCut.CuspCriterion
end
