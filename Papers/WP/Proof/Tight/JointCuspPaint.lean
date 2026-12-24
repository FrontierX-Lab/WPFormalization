import Papers.WP.Proof.Tight.JointCuspAxisTest

/-! Dihedral representations testing capped words, retaining the precise
conjugacy class on a boundary to allow gluing to an adjacent chamber. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspPaint

open Set Function MulAction
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)
open PantsHolonomy WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.External PantsVertex PantsPruning PrunedWeights CuspCriterion

lemma detects {b : D3} {q : Prop} (h : IsConj b (code q)) : b = 1 ↔ q := by
  obtain ⟨u, hu⟩ := isConj_iff.mp h
  rw [← code_eq_one q, ← hu]
  constructor
  · intro hb
    rw [hb, mul_one, mul_inv_cancel]
  exact (map_eq_one_iff (MulAut.conj u) (MulAut.conj u).injective).mp

section Chamber
variable (R : CofiniteSurfaceGroup) (l : SL2Lift (Deck R.val))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {n r : ℕ}
  (κ : Fin r → Classes.Primitive l.group) (hi : Injective κ)
  (hs : ∀ i, InjOn
    (OrbitSurface.projection l.group ∘ (Classes.representative l.group (κ i)).axis)
    (Ico 0 (Classes.length l.group (κ i))))
  (hd : ∀ i j, i ≠ j → Disjoint (Classes.trace l.group (κ i)) (Classes.trace l.group (κ j)))
  (hf : OrbitSurface.area l.group univ ≠ ⊤) (P₀ : PeripheralSystem R.val n)

local notation "β" => peripheralCuspClassEquiv R.val l P₀
local notation "D" => cutData l.group κ hi hs hd hf β
local notation "a₀" => nativeReferencePSLAxis R.val l ∘ κ
local notation "w₀" => labels P₀ a₀
local notation "V[" c "]" => originalNativeRegluingChamber R l P₀ κ hi hs hd hf c
set_option maxHeartbeats 1200000 in
-- Apply chamber_data with the full finite-cut topology in the original deck action.
theorem paint
    (hT : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3)
    (kill : Fin n ⊕ Fin r → Prop) (hv : ∀ c, Valid (kill ∘ index D c)) :
    ∃ f : Deck R.val →* D3, ∀ j, IsConj (f (w₀ j)) (code (kill j)) := by
  have hLocal (c) := chamber_data R l κ hi hs hd hf P₀ c (hT c).1 (hT c).2 kill (hv c)
  have hg (x : Vertex R.val a₀) : LocalData w₀ (code ∘ kill) x := by
    obtain ⟨c, g, hg⟩ := exists_original_native_regluing_vertex_orbit R l P₀ κ hi hs hd hf x
    rw [hg]
    exact local_translate _ _ (hLocal c).1 g
  have hSimple := nativeReferencePSLAxes_simple R.val l κ hs hd
  obtain ⟨f, h⟩ := extend_cut R.val a₀ hSimple w₀ (code ∘ kill) (fun i => ⟨Sum.inr i, rfl⟩) hg
  refine ⟨f, ?_⟩
  intro j
  have hj : ∃ x : Vertex R.val a₀, w₀ j • x = x := by
    rcases j with j|j
    · exact (hLocal ((D).cuspVertex j)).2 (Sum.inl ⟨j, rfl⟩)
    exact (hLocal ((D).edgeVertex (j, 0))).2 (Sum.inr ⟨(j, 0), rfl⟩)
  obtain ⟨x, hx⟩ := hj
  exact h j x hx

end Chamber

variable {n r : ℕ} (A : MulticurveCutData n r)

lemma valid_zero (w : Fin n ⊕ Fin r → ℕ) (ht : Triangle A w)
    (c : Fin A.components) (hn : A.boundaryCount c = 3) :
    Valid ((fun j => w j = 0) ∘ index A c) := by
  intro a b hab ha hb d
  change w (index A c a) = 0 at ha
  change w (index A c b) = 0 at hb
  change w (index A c d) = 0
  by_cases had : a = d
  · rwa [← had]
  by_cases hbd : b = d
  · rwa [← hbd]
  have h := ht c d
  unfold around at h
  rw [Finset.sum_eq_single d] at h
  · omega
  · intro e _ he
    by_cases h₁ : a = e
    · rwa [← h₁]
    by_cases h₂ : b = e
    · rwa [← h₂]
    exact (he (trivalent hn a b e d hab h₁ had h₂ hbd)).elim
  exact fun h => (h (Finset.mem_univ d)).elim

variable {R : CofiniteSurfaceGroup} {g : ℕ}
  (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  (P : PeripheralSystem R.val n) (D : ReferencePants R P g)

include l D in
theorem free (m : ℕ) (i : Fin n) (hn : word P m (P.generator i) ≠ word P m 1) :
    ∃ φ : Deck R.val →* D3, IsConj (φ (P.generator i)) turn ∧
      ∀ a, m ≤ a.val → φ (P.generator a) = 1 := by
  let K := actualReferencePantsCut R l P D
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  let A := cutData l.group K.classes K.injective K.simple K.disjoint hf β
  let f := nativeReferencePSLAxis R.val l ∘ K.classes
  let w := cost P m i ∘ labels P f
  have ht := native R l K.classes K.injective K.simple K.disjoint hf P hT m i
  obtain ⟨φ, hφ⟩ := paint R l K.classes K.injective K.simple K.disjoint hf P hT
    (fun j => w j = 0) (fun c => valid_zero A w ht c (hT c).2)
  refine ⟨φ, ?_, fun a ha => (detects (hφ (.inl a))).mpr (PrunedWeights.free P m i a ha)⟩
  have hp : w (.inl i) ≠ 0 := (PrunedWeights.positive P m i hn).ne'
  have hh := hφ (.inl i)
  rw [code_false hp] at hh
  exact hh

set_option maxHeartbeats 1800000 in
-- Work in the chart extending the tested simple axis and restrict the representation to labels.
include D l in
theorem forced (m : ℕ) (i : Fin n)
    (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (hn : word P m (b 0).deck ≠ word P m 1)
    (h : ∀ φ : Deck R.val →* D3, (∀ a, m ≤ a.val → φ (P.generator a) = 1) →
      (∀ a, ∃ q : Prop, IsConj (φ (P.generator a)) (code q)) → φ (P.generator i) = 1 →
      φ (b 0).deck = 1) :
    word P m (b 0).deck = word P m (P.generator i) := by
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
  have hw := native R l K.classes K.injective K.simple K.disjoint hf P hT m i
  obtain ⟨φ, hφ⟩ := paint R l K.classes K.injective K.simple K.disjoint hf P hT
    (closed A S) (valid A S)
  have h₁ : φ (b 0).deck = 1 := h φ
    (fun a ha => (detects (hφ (.inl a))).mpr (initial A S (Or.inr ha)))
    (fun a => ⟨_, hφ (.inl a)⟩) ((detects (hφ (.inl i))).mpr (initial A S (Or.inl rfl)))
  have hE : closed A S (.inr (ι 0)) := by
    apply (detects (hφ (.inr (ι 0)))).mp
    have ha : pslConjugateOrInverse (f (ι 0)).deck (b 0).deck := by
      unfold f
      rw [comp_apply, show K.classes (ι 0) = _ from hc 0]
      exact (referenceWordClass_eq_iff _ _).mp
        (original_referenceWordClass_native_axis R.val l (b 0))
    exact PantsLeaf.conjugate φ (pslConjugateOrInverse_equivalence.symm ha) h₁
  have hh := forward A m i M P f hT hE hw (by rw [he]; exact hn)
  exact (he m).symm.trans (backward A m i M P f (fun c => (hT c).1) hw hh)

end WP.V5.GenuineChildCut.CuspPaint
end
