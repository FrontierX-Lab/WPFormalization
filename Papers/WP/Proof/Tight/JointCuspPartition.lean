import Papers.WP.Proof.Tight.JointPrunedWeights
import Papers.WP.Proof.Tight.JointPantsLeaf
/-! A competitor which first appears on releasing a cusp cuts off a
planar side. The side contains the protected end and that cusp. Every
other end there was already fillable. This holds for any number of ends. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspPartition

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

def IsPartition (E : MulticurveCutData n 1) (m : ℕ) (i j : Fin n) : Prop :=
  ∃ s : Fin 2, E.edgeVertex (0, s) ≠ E.edgeVertex (0, s.rev) ∧
    E.genus (E.edgeVertex (0, s)) = 0 ∧
    E.cuspVertex i = E.edgeVertex (0, s) ∧ E.cuspVertex j = E.edgeVertex (0, s) ∧
    ∀ a, E.cuspVertex a = E.edgeVertex (0, s) → a = i ∨ m ≤ a.val

lemma kernel (P : PeripheralSystem R.val n) (m : ℕ) (i : Fin n) (a : Deck R.val)
    (hc : word P m a = word P m (P.generator i))
    {G : Type*} [Group G] (f : Deck R.val →* G) (hi : f (P.generator i) = 1)
    (hz : ∀ j, m ≤ j.val → f (P.generator j) = 1) : f a = 1 := by
  have hsub : Subgroup.normalClosure (CuspDefect.freeSet P m) ≤ f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, hj, rfl⟩
    exact hz j hj
  have he (a b : Deck R.val) (h : CuspDefect.relation P m a b) :
      (f a = 1) = (f b = 1) := by
    rcases h with h|h
    · exact propext ⟨PantsLeaf.conjugate f h,
        PantsLeaf.conjugate f (pslConjugateOrInverse_equivalence.symm h)⟩
    have hab : f (a * b⁻¹) = 1 := hsub h
    rw [map_mul, map_inv, mul_inv_eq_one] at hab
    rw [hab]
  let q := Quot.lift (fun a => f a = 1) he
  exact (congrArg q hc).mpr hi

section Full

variable {r : ℕ} (A : MulticurveCutData n r) (m : ℕ) (i j : Fin n)
    {ι : Fin 1 ↪ Fin r} {E : MulticurveCutData n 1} (G : A.Gluing ι E)
    (P : PeripheralSystem R.val n) (f : Fin r → PSLAxis R.val)
local notation "K" => (fun a : Fin n => a = i ∨ m ≤ a.val)
local notation "v₀" => G.vertexMap (source A K (ι 0))

include G in
theorem recognize_side (hj : j.val = m) (hT : ∀ c, A.genus c = 0 ∧ A.boundaryCount c = 3)
    (hE : closed A K (.inr (ι 0)))
    (hw : ∀ t, Triangle A (cost P t i ∘ labels P f))
    (hn : word P m (f (ι 0)).deck ≠ word P m 1)
    (hnew : word P (m + 1) (f (ι 0)).deck ≠ word P (m + 1) (P.generator i)) :
    IsPartition E m i j := by
  have ht := fun c => (hT c).2
  have hp := cusp_in_fibre A K G ht hE
  have hh (t) : cost P t i (f (ι 0)).deck ≤
      ∑ a, if E.cuspVertex a = v₀ then cost P t i (P.generator a) else 0 :=
    bound A (cost P t i ∘ labels P f) K G ht hE (hw t)
  have hi := (inherited P m i (fun a => E.cuspVertex a = v₀) _ (hh m) hp hn).1
  have hj' := newly_protected P m i (fun a => E.cuspVertex a = v₀) _ (hh _) hp hn hnew j hj
  let s := if G.flip 0 then (out A K (ι 0)).rev else out A K (ι 0)
  have h₀ : E.edgeVertex (0, s) = v₀ := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, source]
  have h₁ : E.edgeVertex (0, s.rev) = G.vertexMap (target A K (ι 0)) := by
    rw [G.edge_eq]
    cases h : G.flip 0 <;> simp [s, h, target]
  refine ⟨s, ?_⟩
  rw [h₀, h₁]
  exact ⟨(separates A K G ht hE).symm, planar A K G ht hE (fun c => (hT c).1), hi, hj', hp⟩

end Full

section Native

variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem R.val n) (D : ReferencePants R P g)

def diagram (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b) : MulticurveCutData n 1 :=
  let hs := prescribedNativeTuple_simple_disjoint R.val l b hb
  cutData l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)

set_option maxHeartbeats 2000000 in
-- Work on the same native geometric lift for both the full cut and its singleton coarsening.
include D in
theorem partition (m : ℕ) (i j : Fin n) (hj : j.val = m)
    (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (h : word P m (b 0).deck = word P m (P.generator i))
    (hn : word P m (P.generator i) ≠ word P m 1)
    (hnew : word P (m + 1) (b 0).deck ≠ word P (m + 1) (P.generator i)) :
    IsPartition (diagram l P b hb) m i j := by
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
  have hE : closed A S (.inr (ι 0)) := by
    obtain ⟨φ, hφ⟩ := realization R l K.classes K.injective K.simple K.disjoint hf P hT
      (closed A S) (valid A S)
    apply (hφ (.inr (ι 0))).mp
    exact kernel P m i _ ((he m).trans h) φ
      ((hφ (.inl i)).mpr (initial A S (Or.inl rfl)))
      (fun a ha => (hφ (.inl a)).mpr (initial A S (Or.inr ha)))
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
  refine recognize_side A m i j M P f hj hT hE
    (fun t => native R l K.classes K.injective K.simple K.disjoint hf P hT t i) ?_ ?_
  · rw [he, h]
    exact hn
  rw [he]
  exact hnew

end Native

open Protected

lemma protected_nonzero (hs : Stable g p)
    (P : PeripheralSystem R.val (p + (k + 1))) (D : ReferencePants R P g) (i : Fin p) :
    word P p (P.generator (Fin.castAdd (k + 1) i)) ≠ word P p 1 := by
  intro h
  let j := Fin.natAdd p (0 : Fin (k + 1))
  have h₁ : word P p (P.generator j) = word P p 1 :=
    (word_one P p _).mpr (Subgroup.subset_normalClosure ⟨j, by simp [j], rfl⟩)
  have hh := (CuspDefect.projection_eq_capped (p := p) (k := k + 1) P
    (boundary P j).val (boundary P (Fin.castAdd (k + 1) i)).val).mp (h₁.trans h.symm)
  have he := distinct_protected P (actualWPPeripheral g p hs) D (actualWPPants g p hs) i j hh
  have hi := congrArg Fin.val he
  simp [j] at hi
  omega

theorem obstruction_partition (hs : Stable g p) (L : Fin p → ℝ) (k : ℕ)
    (X : actualWPModuli g (p + (k + 1)) (Fin.append L (fun _ => 0)))
    (hX : X ∈ CuspDefect.obstruction g (p + (k + 1)) (Fin.append L (fun _ => 0)) p) :
    let U := actualWPPeripheral g (p + (k + 1)) (wpSlice_admissible X).1
    let x := marking g (p + (k + 1)) (Fin.append L (fun _ => 0)) X
    let Q := actualWPReference g (p + (k + 1)) (wpSlice_admissible X).1
    ∃ i : Fin p, ∃ c : Cycle U, cycleLength x c ∈ Ioc 0 (L i) ∧
      ∃ b : Fin 1 → PSLAxis Q.val, ∃ hb : IsSimpleCut Q.val b,
        referenceUnorientedWord (b 0).deck = c.val ∧
        ∀ (l : SL2Lift (Deck Q.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ],
          IsPartition (diagram l U b hb) p (Fin.castAdd (k + 1) i) (Fin.natAdd p 0) := by
  intro U x Q
  obtain ⟨i, c, ht, hn, hc, hnew⟩ := CuspDefect.obstruction_interior hs L k X hX
  refine ⟨i, c, ht, ?_⟩
  rcases c.property with ⟨j, hj⟩|⟨a, ha, hsimple⟩
  · exact (hn ⟨j, Subtype.ext hj⟩).elim
  let b : Fin 1 → PSLAxis Q.val := fun _ => a
  have hb : IsSimpleCut Q.val b :=
    ⟨fun _ => hsimple, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  refine ⟨b, hb, ha, ?_⟩
  intro l _ _
  let D := actualWPPants g (p + (k + 1)) (wpSlice_admissible X).1
  rw [← ha] at hc hnew
  exact partition l U D p _ _ (by simp) b hb hc (protected_nonzero hs U D i) hnew

end WP.V5.GenuineChildCut.CuspPartition
end
