import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceTupleOrbitCompleteness
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAmbientWindowReferenceWords
import Papers.WP.Proof.Local.GenuineCutModuli.ActualReferencePantsExtendSimpleCut
import Papers.WP.Proof.Local.GenuineCutModuli.FullRankNativeCutTrivalence
import Papers.WP.Proof.Tight.ProtectedCappedClasses
import Papers.WP.Proof.Tight.JointPantsVertex
import Papers.WP.Proof.Tight.JointCuspOrbit
import Papers.WP.Proof.Geometry.ActualOrderedCoarseGenus
import Papers.WP.Proof.External.MulticurveCutIsomorphism
/-! Recover the single separating cut by gluing all other cuffs.
The trinion with two labelled punctures is a singleton fibre of the
coarsening. No removed edge is incident to that fibre. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.PantsLeaf

open Set Function WP.External PantsVertex

variable {n r p g : ℕ} {A : MulticurveCutData n r} {E : MulticurveCutData n 1}
    {ι : Fin 1 ↪ Fin r}

lemma leaf_labels (v : Fin A.components) (hv : A.boundaryCount v = 3)
    (i j : Fin n) (hij : i ≠ j) (hi : A.cuspVertex i = v) (hj : A.cuspVertex j = v)
    (e : Fin r × Fin 2) (he : A.edgeVertex e = v) (k : Fin n) :
    A.cuspVertex k = v ↔ k = i ∨ k = j := by
  refine ⟨?_, fun h => h.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)⟩
  intro hk
  by_contra! h
  let a : A.Boundary v := .inl ⟨i, hi⟩
  let b : A.Boundary v := .inl ⟨j, hj⟩
  let x : A.Boundary v := .inr ⟨e, he⟩
  let y : A.Boundary v := .inl ⟨k, hk⟩
  have hxy := trivalent (α := A.Boundary v) hv a b x y
    (fun h => hij (congrArg Subtype.val (Sum.inl.inj h))) Sum.inl_ne_inr
    (fun he => h.1 (congrArg Subtype.val (Sum.inl.inj he.symm))) Sum.inl_ne_inr
    (fun he => h.2 (congrArg Subtype.val (Sum.inl.inj he.symm)))
  exact Sum.inr_ne_inl hxy

lemma isolated (G : A.Gluing ι E) (v : Fin A.components)
    (h : ∀ e s, A.edgeVertex (e, s) = v → e = ι 0) (w : Fin A.components) :
    G.vertexMap w = G.vertexMap v ↔ w = v := by
  refine ⟨?_, fun hw => congrArg _ hw⟩
  intro hw
  have hh := G.fiber_connected v w hw.symm
  clear hw
  induction hh with
  | refl => rfl
  | tail _ hl ih =>
    obtain ⟨e, he, h₀|h₁⟩ := hl
    · exact (he ⟨0, (h e 0 (h₀.1.trans ih)).symm⟩).elim
    exact (he ⟨0, (h e 1 (h₁.1.trans ih)).symm⟩).elim

lemma genus (G : A.Gluing ι E) (v : Fin A.components)
    (h : ∀ e s, A.edgeVertex (e, s) = v → e = ι 0) :
    E.genus (G.vertexMap v) = A.genus v := by
  have h₁ : Finset.univ.filter (fun a => G.vertexMap a = G.vertexMap v) = {v} := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, isolated G v h]
  have h₂ : Finset.univ.filter (fun e : Fin r =>
      e ∉ range ι ∧ G.vertexMap (A.edgeVertex (e, 0)) = G.vertexMap v) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨_, hn, hp⟩ := Finset.mem_filter.mp he
    exact hn ⟨0, (h e 0 ((isolated G v h _).mp hp)).symm⟩
  have ht := G.genus_euler (G.vertexMap v)
  rw [h₁, h₂] at ht
  simpa using ht

lemma singleton_cover (h : E.ConnectedWithin Finset.univ) (v : Fin E.components) :
    ∃ s, E.edgeVertex (0, s) = v := by
  have hp := h.2 (E.edgeVertex (0, 0)) (Finset.mem_univ _) v (Finset.mem_univ _)
  cases hp with
  | refl => exact ⟨0, rfl⟩
  | tail _ he =>
    obtain ⟨_, _, e, hl | hr⟩ := he
    · exact ⟨1, (Subsingleton.elim e 0) ▸ hl.2⟩
    exact ⟨0, (Subsingleton.elim e 0) ▸ hr.2⟩

def side (b : Bool) : Fin 2 ≃ Fin 2 where
  toFun t := if b then t.rev else t
  invFun t := if b then t.rev else t
  left_inv t := by cases b <;> simp
  right_inv t := by cases b <;> simp

lemma single_type {B : MulticurveCutData (p + 1) 1} (i : Fin p)
    (hc : B.ConnectedWithin Finset.univ)
    (hχ : (∑ c, B.genus c) + 1 + 1 = g + B.components)
    (b : Bool) (v : Fin B.components)
    (h₀ : B.edgeVertex (0, side b 0) = v) (h₁ : B.edgeVertex (0, side b 1) ≠ v)
    (hg : B.genus v = 0) (hp : ∀ k, B.cuspVertex k = v ↔ k = i.castSucc ∨ k = Fin.last p) :
    Nonempty (B.Isomorphism (CuspOrbit.cut g i)) := by
  let f (t) := B.edgeVertex (0, side b t)
  have hne : f 0 ≠ f 1 := fun h => h₁ (h.symm.trans h₀)
  have hbij : Bijective f := by
    constructor
    · intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne h).elim
      · exact (hne h.symm).elim
      rfl
    intro w
    obtain ⟨s, hs⟩ := singleton_cover hc w
    refine ⟨(side b).symm s, ?_⟩
    dsimp [f]
    rw [(side b).apply_symm_apply]
    exact hs
  let e := Equiv.ofBijective f hbij
  have h₀' : e 0 = v := h₀
  have h₂ : B.components = 2 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr e.symm
  have h₃ : B.genus (e 1) = g := by
    rw [← Equiv.sum_comp e B.genus, Fin.sum_univ_two, h₀', hg] at hχ
    omega
  suffices h : (CuspOrbit.cut g i).Isomorphism B from ⟨h.symm⟩
  refine ⟨e, fun _ => b, ?_, ?_, ?_⟩
  · intro t
    change Fin 2 at t
    fin_cases t
    · exact (congrArg B.genus h₀').trans hg
    exact h₃
  · intro k
    change e (if k ∈ ({i.castSucc, Fin.last p} : Finset (Fin (p + 1))) then 0 else 1) = _
    split
    case isTrue h =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      exact h₀'.trans ((hp k).mpr h).symm
    case isFalse h =>
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      obtain ⟨a, ha⟩ := e.surjective (B.cuspVertex k)
      fin_cases a
      · exact (h ((hp k).mp (ha.symm.trans h₀'))).elim
      exact ha
  · intro t s
    have ht : t = 0 := Subsingleton.elim _ _
    subst t
    rfl

theorem coarsen {C : MulticurveCutData (p + 1) r} {B : MulticurveCutData (p + 1) 1}
    (G : C.Gluing ι B) (i : Fin p)
    (hc : B.ConnectedWithin Finset.univ) (hχ : (∑ c, B.genus c) + 1 + 1 = g + B.components)
    (ht : ∀ c, C.genus c = 0 ∧ C.boundaryCount c = 3)
    (hp : C.cuspVertex i.castSucc = C.cuspVertex (Fin.last p))
    (he : ∃ s, C.edgeVertex (ι 0, s) = C.cuspVertex i.castSucc) :
    Nonempty (B.Isomorphism (CuspOrbit.cut g i)) := by
  let v := C.cuspVertex i.castSucc
  have hne : i.castSucc ≠ Fin.last p := Fin.castSucc_ne_last i
  obtain ⟨s, hs⟩ := he
  have hu (e t) (h : C.edgeVertex (e, t) = v) : (e, t) = (ι 0, s) :=
    unique_edge C v (ht _).2 _ _ hne rfl hp.symm _ _ h hs
  have hu' (e t) (h : C.edgeVertex (e, t) = v) : e = ι 0 := congrArg Prod.fst (hu e t h)
  have eq := isolated G v hu'
  have hb : ∃ b : Bool, side (G.flip 0) (side b 0) = s ∧ side (G.flip 0) (side b 1) ≠ s := by
    generalize G.flip 0 = d
    clear * - d s
    revert d s
    decide
  obtain ⟨b, h₀, h₁⟩ := hb
  refine single_type i hc hχ b (G.vertexMap v) ?_ ?_ ((genus G v hu').trans (ht v).1) ?_
  · rw [G.edge_eq]
    change G.vertexMap (C.edgeVertex (ι 0, side (G.flip 0) (side b 0))) = _
    rw [h₀, hs]
  · rw [G.edge_eq]
    intro he
    exact h₁ (congrArg Prod.snd (hu _ _ ((eq _).mp he)))
  intro k
  rw [G.cusp_eq, eq]
  exact leaf_labels v (ht _).2 _ _ hne rfl hp.symm _ hs k

open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.V5.Local.WPSource
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps WP.V5.Local.Statements Protected WP.V5.Local.WordMinimum

variable {R : CofiniteSurfaceGroup} {G : Type*} [Group G]

lemma conjugate (f : Deck R.val →* G) {x y : Deck R.val}
    (h : pslConjugateOrInverse x y) (hx : f x = 1) : f y = 1 := by
  obtain ⟨d, hd|hd⟩ := h <;> simp [hd, hx]

lemma killed (P : PeripheralSystem R.val (p + 1)) (i : Fin p) (x : Deck R.val)
    (h : cappedWord (p := p) (k := 1) P (referenceUnorientedWord x) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val)
    (f : Deck R.val →* G) (h₀ : f (P.generator i.castSucc) = 1)
    (h₁ : f (P.generator (Fin.last p)) = 1) : f x = 1 := by
  have hsub : Subgroup.normalClosure (range fun j : Fin 1 => P.generator (Fin.natAdd p j)) ≤
      f.ker := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨j, rfl⟩
    change P.generator (Fin.natAdd p j) ∈ f.ker
    rw [show Fin.natAdd p j = Fin.last p by ext; simp [Subsingleton.elim j 0]]
    exact h₁
  have he (a b : Deck R.val) (h : fillRelation (p := p) (k := 1) P a b) :
      (f a = 1) = (f b = 1) := by
    rcases h with h|h
    · exact propext ⟨conjugate f h, conjugate f (pslConjugateOrInverse_equivalence.symm h)⟩
    have hab : f (a * b⁻¹) = 1 := hsub h
    rw [map_mul, map_inv, mul_inv_eq_one] at hab
    rw [hab]
  let q := Quot.lift (fun a => f a = 1) he
  exact (congrArg q h).mpr h₀

lemma canonical (l : SL2Lift (Deck R.val)) [IsCancelSMul l.group ℍ] (b : PSLAxis R.val)
    (c : Classes.Primitive l.group)
    (hc : c = Classes.classOf l.group (nativePrimitiveAxis R.val l b)) (f : Deck R.val →* G)
    (h : f b.deck = 1) : f (nativeReferencePSLAxis R.val l c).deck = 1 := by
  subst c
  exact conjugate f ((referenceWordClass_eq_iff _ _).mp
    (original_referenceWordClass_native_axis R.val l b).symm) h

section Native

variable (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (P : PeripheralSystem R.val (p + 1)) (D : ReferencePants R P g)

def descriptor (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b) :
    MulticurveCutData (p + 1) 1 :=
  let hs := prescribedNativeTuple_simple_disjoint R.val l b hb
  cutData l.group (prescribedNativeTuple R.val l b) hs.1 hs.2.1 hs.2.2
    (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P)

set_option maxHeartbeats 1600000 in
-- Compare the full trivalent descriptor and its singleton coarsening on the same matrix lift.
include D in
theorem classify (i : Fin p) (b : Fin 1 → PSLAxis R.val) (hb : IsSimpleCut R.val b)
    (h : cappedWord (p := p) (k := 1) P (referenceUnorientedWord (b 0).deck) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val) :
    Nonempty ((descriptor l P b hb).Isomorphism (CuspOrbit.cut g i)) := by
  have ht := actual_original_simple_cut_rank_le_pants_dimension l D b hb
  let ι := Fin.castLEEmb ht
  obtain ⟨T, _, hc⟩ := exists_actual_reference_pants_extending_simple_cut R l P D b hb ι
  let K := actualReferencePantsCut R l P T
  let hf := actual_reference_native_finite_area R l
  let β := peripheralCuspClassEquiv R.val l P
  have hg := actual_reference_geometricGenus R l hf P D
  have hT := actual_full_rank_native_cut_trivalent l.group K.classes K.injective K.simple
    K.disjoint hf β hg D.stable rfl
  have hp : i.castSucc ≠ Fin.last p := Fin.castSucc_ne_last i
  have hw := recognize R l K.classes K.injective K.simple K.disjoint hf P hT
    _ _ hp (ι 0) (fun f h₀ h₁ => canonical l (b 0) _ (hc 0) f (killed P i _ h f h₀ h₁))
  let M := nativeOrderedCutGluing l.group K.classes K.injective K.simple K.disjoint hf β ι
  let J := K.injective.comp ι.injective
  let S := fun j => K.simple (ι j)
  let H := fun j k h => K.disjoint (ι j) (ι k) (ι.injective.ne h)
  have he : descriptor l P b hb = cutData l.group (K.classes ∘ ι) J S H hf β := by
    have hκ : K.classes ∘ ι = prescribedNativeTuple R.val l b := funext hc
    unfold descriptor
    congr 1
    · exact hκ.symm
    all_goals exact proof_irrel_heq _ _
  rw [he]
  have hχ := cut_euler l.group (K.classes ∘ ι) J S H hf β
  rw [CompleteFiniteType.completeBorderedGeometry_genus, hg] at hχ
  exact coarsen M i (cut_connected l.group (K.classes ∘ ι) J S H hf β) hχ hT hw.1 hw.2


set_option maxHeartbeats 1400000 in
-- The two actual gluing descriptors index different finite chamber types.
include l D in
theorem same_orbit (M : GeometricMarkingGroup P) (i : Fin p) (b c : PSLAxis R.val)
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (hc : InjOn (projection R.val ∘ c.axis) (Ico 0 c.period))
    (hb' : cappedWord (p := p) (k := 1) P (referenceUnorientedWord b.deck) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val)
    (hc' : cappedWord (p := p) (k := 1) P (referenceUnorientedWord c.deck) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val) :
    referenceUnorientedWord c.deck ∈ ReferenceWordOrbit M b.deck := by
  let B : Fin 1 → PSLAxis R.val := fun _ => b
  let C : Fin 1 → PSLAxis R.val := fun _ => c
  have hB : IsSimpleCut R.val B := ⟨fun _ => hb, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  have hC : IsSimpleCut R.val C := ⟨fun _ => hc, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
  obtain ⟨e⟩ := classify l P D i B hB hb'
  obtain ⟨e'⟩ := classify l P D i C hC hc'
  let K := descriptor l P B hB
  let hs := prescribedNativeTuple_simple_disjoint R.val l B hB
  have hR (v : Fin K.components) :
      ∃ (T : CofiniteSurfaceGroup) (Q : PeripheralSystem T.val (K.boundaryCount v)),
        Nonempty (ReferencePants T Q (K.genus v)) := by
    have st : Stable (K.genus v) (K.boundaryCount v) :=
      native_marked_vertex_stable l.group (prescribedNativeTuple R.val l B) hs.1 hs.2.1 hs.2.2
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv R.val l P) v
    exact ⟨_, _, ⟨actualWPPants _ _ st⟩⟩
  obtain ⟨k, hk⟩ :=
    original_reference_tuples_same_orbit_of_native_cut_isomorphism_with_reference_pants
      R P l B C hB hC M (e.trans e'.symm) hR
  have hsur : Surjective (mappingClassOf P M) := by
    let _ : M.inner.Normal := M.inner_normal
    exact QuotientGroup.mk'_surjective M.inner
  obtain ⟨u, rfl⟩ := hsur k
  have he : referenceWordClass (u.val b.deck) = referenceWordClass c.deck := hk 0
  exact ⟨u, Quot.sound ((referenceWordClass_eq_iff _ _).mp he)⟩


include l D in
theorem test_nonzero (M : GeometricMarkingGroup P) (i : Fin p) (b : PSLAxis R.val)
    (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
    (hb' : cappedWord (p := p) (k := 1) P (referenceUnorientedWord b.deck) =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val)
    {L : Fin (p + 1) → ℝ} (x : BorderedWP.MarkedClass P L) (c : Cycle P)
    (hn : ¬ ∃ j, boundary P j = c)
    (he : cappedWord (p := p) (k := 1) P c.val =
      cappedWord (p := p) (k := 1) P (boundary P i.castSucc).val)
    {t : ℝ} (ht : cycleLength x c ≤ t) :
    referenceOrbitLengthTest M b.deck ((Iic t).indicator fun _ => 1)
      (BorderedWP.forgetMarking P L x) ≠ 0 := by
  have hw : c.val ∈ ReferenceWordOrbit M b.deck := by
    rcases c.property with ⟨j, hj⟩|⟨a, ha, hs⟩
    · exact (hn ⟨j, Subtype.ext hj⟩).elim
    rw [← ha] at he ⊢
    exact same_orbit l P D M i b a hb hs hb' he
  obtain ⟨ρ, hr⟩ := Quot.exists_rep x
  have hex : BorderedWP.toMarkedClass ρ = x := hr
  rw [← hex] at ht ⊢
  rw [cycleLength_interior ρ c hn] at ht
  change referenceOrbitLengthTest M b.deck _ (BorderedWP.toModuli ρ) ≠ 0
  rw [referenceOrbitLengthTest_toModuli, ne_eq, ENNReal.tsum_eq_zero]
  intro h
  have h' := h ⟨c.val, hw⟩
  exact one_ne_zero ((indicator_of_mem (ht : referenceWordLength ρ c.val ∈ Iic t)
    (fun _ => (1 : ℝ≥0∞))).symm.trans h')

end Native

end WP.V5.GenuineChildCut.PantsLeaf
end
