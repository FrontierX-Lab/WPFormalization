import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport
import Papers.WP.Proof.Local.GenuineCutModuli.ActualWeilPeterssonModuliFamily
import Papers.WP.Proof.Tight.JointPantsHolonomy
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberSubgroupComparison
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeChamberOrbitRepresentatives
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalChamberJointReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInternalChamberReferenceAxis
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPantsCurveCrossings
/-! On an actual trivalent cut, the marked words in a chamber
stabilizer are just the conjugates of the peripheral words of that chamber. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsVertex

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

section Pullback

variable {R Γ : SurfaceGroup} {n a k : ℕ} {S : CofiniteSurfaceGroup}
  {P : PeripheralSystem S.val (a + k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}

lemma parabolic_word (L : PeripheralSystem R n) (j : Fin n) (Q : PeripheralSystem Γ a)
    (h : Deck Γ ≤ Deck R) (b : Deck Γ) (d : Deck R)
    (he : Subgroup.inclusion h b = d * L.generator j * d⁻¹) :
    ∃ i, pslConjugateOrInverse (Q.generator i) b := by
  let f := Subgroup.inclusion h
  have hPar : IsParabolicPSL (f b : PSL2) := (L.complete _).mpr
    ⟨j, d, 1, by norm_num, by rw [zpow_one]; exact he⟩
  obtain ⟨i, y, z, _, hz⟩ := (Q.complete b).mp hPar
  have hPrim (c : Deck Γ) (m : ℕ) (hm : 2 ≤ m) (ec : c ^ m = b) : False := by
    have h' : f (c ^ m) = d * L.generator j * d⁻¹ := ec.symm ▸ he
    rw [map_pow] at h'
    apply (L.primitive j).2 ((MulAut.conj d).symm (f c)) m hm
    rw [← map_pow, h']
    exact (MulAut.conj d).symm_apply_apply _
  let p : Deck Γ := y * Q.generator i * y⁻¹
  have hPow : b = p ^ z := by
    rw [←show (MulAut.conj y) (Q.generator i) = p from rfl, ← map_zpow, MulAut.conj_apply]
    exact hz
  refine ⟨i, y, ?_⟩
  rcases eq_or_inv_of_primitive_zpow p b hPrim z hPow with h | h
  · exact Or.inl h
  right
  rw [h]
  dsimp [p]
  group

lemma simple_axis (h : Deck Γ ≤ Deck R) (b : Deck Γ) (d : Deck R) (a : PSLAxis R)
    (ha : InjOn (projection R ∘ a.axis) (Ico 0 a.period))
    (he : Subgroup.inclusion h b = d * a.deck * d⁻¹) :
    ∃ u : PSLAxis Γ, u.deck = b ∧ InjOn (projection Γ ∘ u.axis) (Ico 0 u.period) := by
  let t := signedTranslatedPSLAxis a d false
  let f := Subgroup.inclusion h
  have ht : f b = t.deck := he
  let u : PSLAxis Γ :=
    { deck := b
      axis := t.axis
      isometry := t.isometry
      period := t.period
      period_pos := t.period_pos
      translates := fun s => by
        change (f b : PSL2) • t.axis s = _
        rw [ht]
        exact t.translates s
      primitive := fun c m hm hc => t.primitive (f c) m hm (by rw [← map_pow, hc, ht]) }
  refine ⟨u, rfl, ?_⟩
  intro x hx y hy e
  obtain ⟨g, hg⟩ := (projection_eq_iff Γ (u.axis x) (u.axis y)).mp e
  apply ha hx hy
  apply (projection_eq_iff R (a.axis x) (a.axis y)).mpr
  refine ⟨d⁻¹ * f g * d, ?_⟩
  rw [mul_smul, mul_smul]
  change f g • (d • a.axis x) = d • a.axis y at hg
  rw [hg, inv_smul_smul]

lemma trinion_peripheral (M : CoreMarking S Γ P Q B) (D : ReferencePants S P 0)
    (hn : a + k = 3) (b : PSLAxis Γ) (hb : InjOn (projection Γ ∘ b.axis) (Ico 0 b.period)) :
    ∃ i, pslConjugateOrInverse (B.axis i).deck b.deck := by
  by_contra! h
  obtain ⟨c, _, hc⟩ := original_chamber_core_marking_pulls_back_simple_waist M b hb h
  let l := classicalLift (Deck S.val) S.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck S.val) S.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck S.val) S.val.property.2
  have hs : IsSimpleCut S.val (fun _ : Fin 1 => c) :=
    ⟨fun _ => hc, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have h' := actual_original_simple_cut_rank_le_pants_dimension l D _ hs
  rw [hn] at h'
  exact (by decide : ¬ 1 ≤ pantsDimension 0 3) h'


variable {r : ℕ}

def labels (L : PeripheralSystem R n) (cut : Fin r → PSLAxis R) : Fin n ⊕ Fin r → Deck R :=
  Sum.elim L.generator (fun j => (cut j).deck)

lemma separate (L : PeripheralSystem R n) (i : Fin n) (b : PSLAxis R) :
    ¬ pslConjugateOrInverse (L.generator i) b.deck := by
  have ha : IsAxial (b.deck : PSL2) :=
    ⟨b.axis, b.isometry, b.period, b.period_pos, b.translates⟩
  intro h
  apply parabolic_not_axial _ ha
  apply (L.complete b.deck).mpr
  obtain ⟨d, hd | hd⟩ := h
  · exact ⟨i, d, 1, by decide, by rw [zpow_one, hd]⟩
  · exact ⟨i, d, -1, by decide, by rw [zpow_neg_one, hd]⟩

lemma distinct (L : PeripheralSystem R n) (cut : Fin r → PSLAxis R) (hs : IsSimpleCut R cut)
    (i j : Fin n ⊕ Fin r)
    (h : pslConjugateOrInverse (labels L cut i) (labels L cut j)) : i = j := by
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg Sum.inl (of_not_not (fun hne => L.distinct i j hne h))
  · exact (separate L i (cut j) h).elim
  · exact (separate L j (cut i) (pslConjugateOrInverse_equivalence.symm h)).elim
  apply congrArg Sum.inr
  by_contra hne
  have he := pslAxisTrace_eq_of_conjugateOrInverse (cut i) (cut j) h
  have hd := hs.2 i j hne
  rw [← he] at hd
  have hmem : projection R ((cut j).axis 0) ∈ pslAxisTrace R (cut j) := ⟨_, ⟨0, rfl⟩, rfl⟩
  exact Set.disjoint_left.mp hd hmem hmem

lemma pulls_back (L : PeripheralSystem R n) (cut : Fin r → PSLAxis R) (hs : IsSimpleCut R cut)
    (h : Deck Γ ≤ Deck R) (M : CoreMarking S Γ P Q B) (D : ReferencePants S P 0)
    (hn : a + k = 3) (i : Fin n ⊕ Fin r) (d : Deck R) (x : Deck S.val)
    (he : Subgroup.inclusion h (M.equivalence x) = d * labels L cut i * d⁻¹) :
    ∃ j, pslConjugateOrInverse (P.generator j) x := by
  have hh (j : Fin (a + k)) (hj : pslConjugateOrInverse (M.equivalence (P.generator j))
      (M.equivalence x)) : ∃ v, pslConjugateOrInverse (P.generator v) x := by
    have hp := pslConjugateOrInverse_map M.equivalence.symm hj
    rw [M.equivalence.symm_apply_apply, M.equivalence.symm_apply_apply] at hp
    exact ⟨j, hp⟩
  rcases i with i|i
  · obtain ⟨v, hv⟩ := parabolic_word L i Q h _ d he
    exact hh _ (pslConjugateOrInverse_equivalence.trans (M.cusp_labels v) hv)
  obtain ⟨u, hu, hu'⟩ := simple_axis h _ d (cut i) (hs.1 i) he
  obtain ⟨v, hv⟩ := trinion_peripheral M D hn u hu'
  rw [hu] at hv
  exact hh _ (pslConjugateOrInverse_equivalence.trans (M.boundary_labels v) hv)

end Pullback

open WP.External

def index {n r : ℕ} (A : MulticurveCutData n r) (x : Fin A.components) :
    A.Boundary x → Fin n ⊕ Fin r :=
  Sum.elim (fun u => Sum.inl u.val) (fun u => Sum.inr u.val.1)

lemma fixed {R : SurfaceGroup} {V : Type*} [MulAction (Deck R) V]
    {a : Deck R} {x : V} (b : stabilizer (Deck R) x) (h : pslConjugateOrInverse a b.val) :
    ∃ y : V, a • y = y := by
  have h' := mem_stabilizer_iff.mp b.property
  obtain ⟨d, hd|hd⟩ := h
  · refine ⟨d⁻¹ • x, ?_⟩
    rw [hd, mul_smul, mul_smul] at h'
    simpa only [inv_smul_smul] using congrArg (fun z => d⁻¹ • z) h'
  refine ⟨d⁻¹ • x, ?_⟩
  rw [hd, mul_smul, mul_smul] at h'
  have ha : a⁻¹ • (d⁻¹ • x) = d⁻¹ • x := by
    simpa only [inv_smul_smul] using congrArg (fun z => d⁻¹ • z) h'
  simpa only [smul_inv_smul] using (congrArg (fun z => a • z) ha).symm
section Chamber
open FiniteCut.GlobalFactory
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
local notation "F" => orderedCut l.group κ
local notation "v[" c "]" => (componentEquiv l.group κ hi hs hd hf β).symm c
local notation "z[" c "]" => GlobalFactory.lift l.group F (v[c])
local notation "hz[" c "]" => GlobalFactory.lift_mem l.group F (v[c])
local notation "Γ[" c "]" => cutSurface R.val l F (z[c])
local notation "m[" c "]" => orderedNativeMixedLift R l κ hi hs hd hf β c
local notation "hSub[" c "]" => original_finite_cut_deck_inclusion R l F (z[c]) (Γ[c]) (m[c]) rfl
local notation "E[" c "]" => originalPieceCuspWallOrder D c
local notation "ce[" c "]" => (Fintype.equivFin {j : Fin n // (D).cuspVertex j = c}).symm
local notation "be[" c "]" => (Fintype.equivFin {j : Fin r × Fin 2 // (D).edgeVertex j = c}).symm
local notation "Q[" c "]" => orderedNativeMixedCusps R l κ hi hs hd hf β c (ce[c])
local notation "B[" c "]" => orderedNativeMixedBoundary R l κ hi hs hd hf β c (be[c])


local notation "a₀" => nativeReferencePSLAxis R.val l ∘ κ
local notation "w₀" => labels P₀ a₀
local notation "V[" c "]" => originalNativeRegluingChamber R l P₀ κ hi hs hd hf c
local notation "J[" c "]" => originalNativeRegluingStabilizer R l P₀ κ hi hs hd hf c

set_option maxHeartbeats 1800000 in
-- The parent stabilizer and native child inclusion compare through three marking equivalences.
theorem chamber_data (c : Fin (D).components) (hc : (D).genus c = 0)
    (hn : (D).boundaryCount c = 3) (kill : Fin n ⊕ Fin r → Prop)
    (hv : Valid (kill ∘ index D c)) :
    LocalData w₀ (code ∘ kill) (V[c]) ∧
      ∀ b : (D).Boundary c, ∃ y : Vertex R.val a₀, w₀ (index D c b) • y = y := by
  let u := Fintype.equivFin ((D).Boundary c)
  let e : Fin ((D).boundaryCount c) ≃ Fin 3 := finCongr hn
  let st : Stable 0 3 := by decide
  let P := actualWPPeripheral 0 3 st
  let T := actualWPPants 0 3 st
  let e' := (E[c]).trans e
  let P' := reindexPeripheral P e'
  let T' := WP.V5.CutComponentFamily.reindexReferencePants P e' T
  have hC := native_cofinite_pieceDomain_eq_core R l κ hs hd (z[c]) (hz[c])
  obtain ⟨M, _, _⟩ := original_finite_cut_chamber_restricts_to_actual_mixed_slice
    R l F (z[c]) (Γ[c]) (m[c]) rfl (hz[c]) P₀ (Q[c]) hf
    (orderedCut_simple l.group κ hs) (orderedCut_disjoint l.group κ hd) hC P' (B[c]) T' hc
  let J := M.equivalence.trans ((m[c]).equivalence.symm.trans (J[c]))
  have he (b) : (J b).val = markedChamberDeckEmbedding M (hSub[c]) b :=
    original_native_regluing_stabilizer_eq_complete_child_inclusion R l P₀ κ hi hs hd hf c _
  let f : (D).Boundary c ≃ Fin 3 := u.trans e
  have hu (b : (D).Boundary c) :
      pslConjugateOrInverse (w₀ (index D c b)) (J (P.generator (f b))).val := by
    rw [he]
    rcases b with t|t
    · exact original_reference_marked_chamber_cusp_word_reindex R l κ hi hs hd hf P₀ c e P M t
    exact original_reference_marked_chamber_boundary_word_reindex R l κ hi hs hd hf P₀ c e P M t
  refine ⟨?_, fun b => fixed _ (hu b)⟩
  have hSimple := nativeReferencePSLAxes_simple R.val l κ hs hd
  refine local_trinion w₀ (distinct P₀ a₀ hSimple) kill (V[c]) _ P T J
    (index D c ∘ f.symm) ?_ ?_ ?_
  · intro j
    have hj := hu (f.symm j)
    rw [f.apply_symm_apply] at hj
    exact hj
  · intro i j hij h₁ h₂ k
    exact hv _ _ (fun h => hij (f.symm.injective h)) h₁ h₂ (f.symm k)
  intro i d h
  let b : stabilizer (Deck R.val) (V[c]) := ⟨d * w₀ i * d⁻¹, h⟩
  have hb := (he (J.symm b)).symm.trans (congrArg Subtype.val (J.apply_symm_apply b))
  have hn' := Fin.equiv_iff_eq.mp ⟨e'⟩
  obtain ⟨j, hj⟩ := pulls_back P₀ a₀ hSimple (hSub[c]) M T' hn' i d _ hb
  exact ⟨e' j, hj⟩

set_option maxHeartbeats 1200000 in
-- Apply chamber_data with the full finite-cut topology in the original deck action.
theorem realization
    (hT : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3)
    (kill : Fin n ⊕ Fin r → Prop) (hv : ∀ c, Valid (kill ∘ index D c)) :
    ∃ f : Deck R.val →* D3, ∀ j, f (w₀ j) = 1 ↔ kill j := by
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
  obtain ⟨u, hu⟩ := isConj_iff.mp (h j x hx)
  change u * f (w₀ j) * u⁻¹ = code (kill j) at hu
  rw [← code_eq_one (kill j), ← hu]
  constructor
  · intro h₁
    rw [h₁, mul_one, mul_inv_cancel]
  · intro h₁
    exact (map_eq_one_iff (MulAut.conj u) (MulAut.conj u).injective).mp h₁

end Chamber

section Detect

variable {n r : ℕ} (A : MulticurveCutData n r)

def mask (i j : Fin n) : Fin n ⊕ Fin r → Prop
  | .inl t => t = i ∨ t = j ∨ (A.cuspVertex i = A.cuspVertex j ∧
      A.cuspVertex t = A.cuspVertex i)
  | .inr e => A.cuspVertex i = A.cuspVertex j ∧
      ∃ s, A.edgeVertex (e, s) = A.cuspVertex i

lemma trivalent {α : Type*} [Fintype α] (h : Fintype.card α = 3)
    (a b c d : α) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    c = d := by
  let e := (Fintype.equivFin α).trans (finCongr h)
  have h₁ := e.injective.ne hab
  have h₂ := e.injective.ne hac
  have h₃ := e.injective.ne had
  have h₄ := e.injective.ne hbc
  have h₅ := e.injective.ne hbd
  apply e.injective
  omega

lemma unique_edge (v : Fin A.components) (hv : A.boundaryCount v = 3)
    (i j : Fin n) (hij : i ≠ j) (hi : A.cuspVertex i = v) (hj : A.cuspVertex j = v)
    (e f : Fin r × Fin 2) (he : A.edgeVertex e = v) (hf : A.edgeVertex f = v) :
    e = f := by
  let a : A.Boundary v := .inl ⟨i, hi⟩
  let b : A.Boundary v := .inl ⟨j, hj⟩
  let x : A.Boundary v := .inr ⟨e, he⟩
  let y : A.Boundary v := .inr ⟨f, hf⟩
  have hxy := trivalent (α := A.Boundary v) hv a b x y
    (fun h => hij (congrArg Subtype.val (Sum.inl.inj h))) Sum.inl_ne_inr
    Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
  exact congrArg Subtype.val (Sum.inr.inj hxy)

lemma valid_mask (i j : Fin n) (hij : i ≠ j) (hn : A.boundaryCount (A.cuspVertex i) = 3)
    (v : Fin A.components) : Valid (mask A i j ∘ index A v) := by
  intro a b hab ha hb c
  by_cases h : A.cuspVertex i = A.cuspVertex j
  · by_cases h' : v = A.cuspVertex i
    · rcases c with c|c
      · exact Or.inr (Or.inr ⟨h, c.property.trans h'⟩)
      exact ⟨h, c.val.2, c.property.trans h'⟩
    exfalso
    have aux (t : {t : Fin n // A.cuspVertex t = v})
        (ht : (mask A i j ∘ index A v) (.inl t)) : False := by
      apply h'
      apply t.property.symm.trans
      rcases ht with e|e|e
      · exact congrArg A.cuspVertex e
      · exact (congrArg A.cuspVertex e).trans h.symm
      exact e.2
    rcases a with a|a
    · exact aux a ha
    rcases b with b|b
    · exact aux b hb
    obtain ⟨_, x, hx⟩ := ha
    obtain ⟨_, y, hy⟩ := hb
    have he := unique_edge A _ hn i j hij rfl h.symm _ _ hx hy
    have h₁ := congrArg Prod.fst he
    change a.val.1 = b.val.1 at h₁
    have h₂ := congrArg Prod.snd he
    change x = y at h₂
    have h₃ : a.val.2 ≠ x := fun e =>
      h' ((a.property.symm.trans
        (congrArg A.edgeVertex (show a.val = (a.val.1, x) from Prod.ext rfl e))).trans hx)
    have h₄ : b.val.2 ≠ y := fun e =>
      h' ((b.property.symm.trans
        (congrArg A.edgeVertex (show b.val = (b.val.1, y) from Prod.ext rfl e))).trans hy)
    exact hab (congrArg Sum.inr (Subtype.ext (Prod.ext h₁ (by omega))))
  exfalso
  rcases a with a|a
  case inr => exact h ha.1
  rcases b with b|b
  case inr => exact h hb.1
  have h₁ : a.val ≠ b.val := fun e => hab (congrArg Sum.inl (Subtype.ext e))
  have h₂ : A.cuspVertex a.val = A.cuspVertex b.val := a.property.trans b.property.symm
  change a.val = i ∨ a.val = j ∨ _ at ha
  change b.val = i ∨ b.val = j ∨ _ at hb
  rcases ha with ha|ha|ha <;> rcases hb with hb|hb|hb <;> grind

end Detect
section Recognition
open FiniteCut.GlobalFactory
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

/-- Every selected cuff killed by all homomorphisms killing two given
punctures must bound a trinion with precisely those two labels. -/
theorem recognize (hT : ∀ c, (D).genus c = 0 ∧ (D).boundaryCount c = 3)
    (i j : Fin n) (hij : i ≠ j) (e : Fin r)
    (h : ∀ f : Deck R.val →* D3, f (P₀.generator i) = 1 → f (P₀.generator j) = 1 →
      f (nativeReferencePSLAxis R.val l (κ e)).deck = 1) :
    (D).cuspVertex i = (D).cuspVertex j ∧
      ∃ s, (D).edgeVertex (e, s) = (D).cuspVertex i := by
  obtain ⟨f, hf'⟩ := realization R l κ hi hs hd hf P₀ hT (mask D i j)
    (valid_mask D i j hij (hT _).2)
  exact (hf' (.inr e)).mp (h f ((hf' (.inl i)).mpr (Or.inl rfl))
    ((hf' (.inl j)).mpr (Or.inr (Or.inl rfl))))

end Recognition

end WP.V5.GenuineChildCut.PantsVertex
end
