import Papers.WP.Proof.Topology.ActualMixedAffineNormalization

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation unitInterval _root_.Topology
open WP.Topology.ActualMixedNormalization WP.Topology.PartialMatchingClassification

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces

/-- A genuine nonunit original deck label is a member of the SAME whole-contact catalog. -/
theorem trueSeam_exists_of_deck_label (Γ : Subgroup SL(2, ℝ)) (o : ℍ)
    (G : Finset Γ) (hG : 1 ∉ G) {T : Type*} [Finite T]
    (f : G ⊕ T → ℂ →ᴬ[ℝ] ℝ) (hc : klein o ∈ interior (affineRegion f))
    (hseam : ∀ a : G, f (.inl a) = kleinComparisonAffine o (a.val • o))
    (label : Fin (affineVertices f).card → G ⊕ T)
    (hlabel : ∀ i, affineContact f (label i) = segment ℝ
      (orderedAffineVertex f (klein o) hc i)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)))
    (i : Fin (affineVertices f).card) (a : G) (hi : label i = .inl a) :
    ∃ s : trueCyclicSeamLabels Γ o f hc, s.val.1 = i := by
  have he : closedRelativeDeckContact Γ o f a.val = segment ℝ
      (orderedAffineVertex f (klein o) hc i)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)) := by
    rw [← hlabel i]
    ext w
    simp only [closedRelativeDeckContact, affineContact, hi, hseam a,
      kleinComparisonAffine_apply]
  exact ⟨⟨⟨i, a.val⟩, (fun h => hG (h ▸ a.property)), he⟩, rfl⟩

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f)) (hcompact : IsCompact (affineRegion f))
variable (hm : ∀ s : trueCyclicSeamLabels Γ o f hc,
  ∃ j : Fin (affineVertices f).card,
    closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
      (orderedAffineVertex f (klein o) hc j)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)))
variable (arc : Fin (affineVertices f).card → I → ℍ)
variable (hEmb : ∀ i, Function.Injective (arc i))
variable (ψ : trueCyclicSeamLabels Γ o f hc → I ≃ₜ I)
variable (htrans : ∀ s t, s.val.2⁻¹ • arc s.val.1 t =
  arc (trueSeamMate Γ o f hc hm s).val.1 (ψ s t))

omit [IsCancelSMul Γ ℍ] in
include hcompact hEmb htrans in
/-- Independently chosen real mate parameters are forced to be exact inverses by
original matrix inverse transport and original closed-arc injectivity. -/
theorem trueSeam_parameters_inverse (s : trueCyclicSeamLabels Γ o f hc) :
    ψ (trueSeamMate Γ o f hc hm s) = (ψ s).symm := by
  apply Homeomorph.ext
  intro u
  apply (ψ s).injective
  rw [Homeomorph.apply_symm_apply]
  apply hEmb (trueSeamMate Γ o f hc hm s).val.1
  have hv : s.val.2 • arc (trueSeamMate Γ o f hc hm s).val.1 u =
      arc s.val.1 (ψ (trueSeamMate Γ o f hc hm s) u) := by
    simpa only [trueSeamMate_matrix, inv_inv,
      trueSeamMate_involutive Γ o f hc hcompact hm s] using
        htrans (trueSeamMate Γ o f hc hm s) u
  calc
    arc (trueSeamMate Γ o f hc hm s).val.1 (ψ s (ψ (trueSeamMate Γ o f hc hm s) u)) =
        s.val.2⁻¹ • arc s.val.1 (ψ (trueSeamMate Γ o f hc hm s) u) := (htrans s _).symm
    _ = s.val.2⁻¹ • (s.val.2 • arc (trueSeamMate Γ o f hc hm s).val.1 u) :=
      congrArg (fun x : ℍ => s.val.2⁻¹ • x) hv.symm
    _ = arc (trueSeamMate Γ o f hc hm s).val.1 u := inv_smul_smul _ _

include hcompact hEmb in
/-- Extend only the actual nonfixed seam involution; every other original mixed
piece stays free. No graph/kernel equality is used to define the mate. -/
theorem exists_mixed_matching {n : ℕ}
    (enum : Fin n ≃ MixedBoundaryPiece f (klein o) hc)
    (phys : Fin (affineVertices f).card → Prop)
    (hnphys : ∀ i, ¬phys i → ∃ s : trueCyclicSeamLabels Γ o f hc, s.val.1 = i)
    (hnseam : ∀ s : trueCyclicSeamLabels Γ o f hc, ¬phys s.val.1)
    (hnorm : ∀ s : trueCyclicSeamLabels Γ o f hc,
      ∃ Ψ : I ≃ₜ I, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧
        ∀ t, s.val.2⁻¹ • arc s.val.1 t =
          arc (trueSeamMate Γ o f hc hm s).val.1 (Ψ t)) :
    ∃ M : FiniteSideMatching n,
      (∀ s : trueCyclicSeamLabels Γ o f hc,
        enum (M.mate (enum.symm (.inl s.val.1))) =
          .inl (trueSeamMate Γ o f hc hm s).val.1) ∧
      (∀ j, M.mate j = j ↔
        (∃ i, enum j = .inl i ∧ phys i) ∨ ∃ k, enum j = .inr k) ∧
      (∀ j, M.mate j ≠ j → ∃ s : trueCyclicSeamLabels Γ o f hc,
        enum j = .inl s.val.1) ∧
      ∃ η : Fin n → I ≃ₜ I,
        (∀ j, η j 0 = 0) ∧ (∀ j, η j 1 = 1) ∧
        (∀ j, M.mate j = j → η j = Homeomorph.refl I) ∧
        ∀ s : trueCyclicSeamLabels Γ o f hc, ∀ t : I,
          s.val.2⁻¹ • arc s.val.1 (η (enum.symm (.inl s.val.1)) t) =
            arc (trueSeamMate Γ o f hc hm s).val.1
              (η (enum.symm (.inl (trueSeamMate Γ o f hc hm s).val.1)) (symm t)) := by
  classical
  let emb : trueCyclicSeamLabels Γ o f hc ↪ MixedBoundaryPiece f (klein o) hc :=
    ⟨fun s => .inl s.val.1, fun _ _ h =>
      trueSeam_side_injective Γ o f hc hcompact (Sum.inl.inj h)⟩
  let m := (trueSeamMateEquiv Γ o f hc hcompact hm).viaEmbedding emb
  have hms (s : trueCyclicSeamLabels Γ o f hc) :
      m (emb s) = emb (trueSeamMate Γ o f hc hm s) :=
    Equiv.Perm.viaEmbedding_apply _ _ s
  have hmn (a) (ha : a ∉ range emb) : m a = a :=
    Equiv.Perm.viaEmbedding_apply_of_notMem _ _ a ha
  have hmi : Function.Involutive m := by
    intro a
    by_cases ha : a ∈ range emb
    · obtain ⟨s, rfl⟩ := ha
      rw [hms, hms, trueSeamMate_involutive Γ o f hc hcompact hm s]
    · rw [hmn a ha, hmn a ha]
  have hfix (a) : m a = a ↔ a ∉ range emb := by
    constructor
    · rintro he ⟨s, rfl⟩
      exact trueSeamMate_ne_self Γ o f hc hm s (emb.injective ((hms s).symm.trans he))
    · exact hmn a
  let M : FiniteSideMatching n :=
    ⟨enum.trans (m.trans enum.symm), fun j => by
      change enum.symm (m (enum (enum.symm (m (enum j))))) = j
      rw [enum.apply_symm_apply, hmi, enum.symm_apply_apply]⟩
  have hMe (j) : enum (M.mate j) = m (enum j) := enum.apply_symm_apply _
  have hMf (j) : M.mate j = j ↔ enum j ∉ range emb := by
    rw [← enum.injective.eq_iff, hMe, hfix]
  have hMs (s : trueCyclicSeamLabels Γ o f hc) :
      enum (M.mate (enum.symm (.inl s.val.1))) =
        .inl (trueSeamMate Γ o f hc hm s).val.1 := by
    rw [hMe, enum.apply_symm_apply]
    exact hms s
  have hPair' (j) (hj : M.mate j ≠ j) :
      ∃ s : trueCyclicSeamLabels Γ o f hc, enum j = emb s := by
    have hmem : enum j ∈ range emb := Classical.byContradiction
      (fun h => hj ((hMf j).mpr h))
    obtain ⟨s, hs⟩ := hmem
    exact ⟨s, hs.symm⟩
  choose Ψ hΨ h0 h1 hT using hnorm
  let Ψ' := Function.extend emb Ψ (fun _ => Homeomorph.refl I)
  have hΨ' (s) : Ψ' (emb s) = Ψ s := emb.injective.extend_apply _ _ s
  let Ψn (j : Fin n) := Ψ' (enum j)
  have hpn (s) : Ψn (enum.symm (emb s)) = Ψ s := by
    change Ψ' (enum (enum.symm (emb s))) = Ψ s
    rw [enum.apply_symm_apply, hΨ']
  have hPa (j) (hj : M.mate j ≠ j) :
      ∃ s : trueCyclicSeamLabels Γ o f hc, j = enum.symm (emb s) := by
    obtain ⟨s, hs⟩ := hPair' j hj
    exact ⟨s, enum.injective (hs.trans (enum.apply_symm_apply _).symm)⟩
  have hPmate (s) : M.mate (enum.symm (emb s)) =
      enum.symm (emb (trueSeamMate Γ o f hc hm s)) :=
    enum.injective ((hMs s).trans (enum.apply_symm_apply _).symm)
  have hpninv (j) (hj : M.mate j ≠ j) : Ψn (M.mate j) = (Ψn j).symm := by
    obtain ⟨s, rfl⟩ := hPa j hj
    rw [hPmate, hpn, hpn]
    exact trueSeam_parameters_inverse Γ o f hc hcompact hm arc hEmb Ψ hT s
  obtain ⟨η, hη0, hη1, hηfree, hη⟩ := exists_pair_parameters M.mate M.involutive Ψn
    (fun j hj => by obtain ⟨s, rfl⟩ := hPa j hj; rw [hpn]; exact h0 s)
    (fun j hj => by obtain ⟨s, rfl⟩ := hPa j hj; rw [hpn]; exact h1 s) hpninv
  refine ⟨M, hMs, ?_, (fun j hj => hPair' j hj), η, hη0, hη1, hηfree, ?_⟩
  · intro j
    rw [hMf]
    cases he : enum j with
    | inl i =>
      constructor
      · intro h
        have hp : phys i := by
          by_contra hn
          obtain ⟨s, hs⟩ := hnphys i hn
          exact h ⟨s, by change Sum.inl s.val.1 = Sum.inl i; rw [hs]⟩
        exact Or.inl ⟨i, rfl, hp⟩
      · rintro (⟨k, hk, hp⟩ | ⟨k, hk⟩)
        · have hki := Sum.inl.inj hk
          subst k
          rintro ⟨s, hs⟩
          exact hnseam s (by have hsi := Sum.inl.inj hs; simpa only [hsi] using hp)
        · cases hk
    | inr k =>
      constructor
      · intro _; exact Or.inr ⟨k, rfl⟩
      · intro _; rintro ⟨s, hs⟩
        change Sum.inl s.val.1 = Sum.inr k at hs
        cases hs
  · intro s t
    have hne : M.mate (enum.symm (emb s)) ≠ enum.symm (emb s) := by
      intro he
      exact (hMf _).mp he ⟨s, (enum.apply_symm_apply (emb s)).symm⟩
    have he := hη _ hne t
    rw [hpn, hPmate] at he
    exact (hT s _).trans (congrArg (arc (trueSeamMate Γ o f hc hm s).val.1) he)

include hcompact in
/-- A true paired retained side cannot carry a physical label: the actual physical
fiber is singleton against the WHOLE old D, whereas its mate is a distinct cyclic side. -/
theorem trueSeam_not_physical (C : Set ℍ)
    (phys : Fin (affineVertices f).card → Prop)
    (hArcD : ∀ i t, arc i t ∈ fundamentalDomain Γ C o)
    (hSideFib : ∀ i j (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
      arc i s = arc j t → i = j)
    (hPhys : ∀ i, phys i → ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < 1 →
      ∀ y ∈ fundamentalDomain Γ C o,
      OrbitSurface.projection Γ (arc i t) = OrbitSurface.projection Γ y → arc i t = y)
    (hNorm : ∀ s : trueCyclicSeamLabels Γ o f hc,
      ∃ Ψ : I ≃ₜ I, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧
        ∀ t, s.val.2⁻¹ • arc s.val.1 t =
          arc (trueSeamMate Γ o f hc hm s).val.1 (Ψ t))
    (s : trueCyclicSeamLabels Γ o f hc) : ¬phys s.val.1 := by
  intro hp
  obtain ⟨Ψ, _hΨ, _h0, _h1, hT⟩ := hNorm s
  let t : I := ⟨1 / 2, by constructor <;> norm_num⟩
  have ht0 : 0 < (t : ℝ) := by norm_num [t]
  have ht1 : (t : ℝ) < 1 := by norm_num [t]
  have he := congrArg (OrbitSurface.projection Γ) (hT t)
  rw [OrbitSurface.projection_smul] at he
  have hv := hPhys s.val.1 hp t ht0 ht1 _ (hArcD _ _) he
  exact trueSeamMate_index_ne Γ o f hc hcompact hm s
    (hSideFib _ _ (Ψ t) t ht0 ht1 hv.symm)

include hcompact in
/-- Every actual CLOSED side generator is exactly one normalized matching generator,
and conversely; the proof retains all endpoint parameters. -/
theorem mixed_matching_step_iff {n : ℕ} (A : Set ℍ)
    (allArc : MixedBoundaryPiece f (klein o) hc → I → ℍ)
    (hRange : ∀ i, range (allArc (.inl i)) = mixedRetainedSide f (klein o) hc A i)
    (enum : Fin n ≃ MixedBoundaryPiece f (klein o) hc) (M : FiniteSideMatching n)
    (hMs : ∀ s : trueCyclicSeamLabels Γ o f hc,
      enum (M.mate (enum.symm (.inl s.val.1))) =
        .inl (trueSeamMate Γ o f hc hm s).val.1)
    (hPair : ∀ j, M.mate j ≠ j → ∃ s : trueCyclicSeamLabels Γ o f hc,
      enum j = .inl s.val.1)
    (η : Fin n → I ≃ₜ I)
    (hNorm : ∀ s : trueCyclicSeamLabels Γ o f hc, ∀ t : I,
      s.val.2⁻¹ • allArc (.inl s.val.1) (η (enum.symm (.inl s.val.1)) t) =
        allArc (.inl (trueSeamMate Γ o f hc hm s).val.1)
          (η (enum.symm (.inl (trueSeamMate Γ o f hc hm s).val.1)) (symm t)))
    (p'' : closedBall (0 : ℂ) 1 ≃ₜ A)
    (hp : ∀ j t, (p'' (M.arc j t)).val = allArc (enum j) (η j t))
    (x y : closedBall (0 : ℂ) 1) :
    M.relation x y ↔ cutSideStep Γ o f hc A (p'' x) (p'' y) := by
  constructor
  · rintro ⟨j, hj, t, rfl, rfl⟩
    obtain ⟨s, hs⟩ := hPair j hj
    have hjs : j = enum.symm (.inl s.val.1) :=
      enum.injective (hs.trans (enum.apply_symm_apply _).symm)
    subst j
    have hmi : M.mate (enum.symm (.inl s.val.1)) =
        enum.symm (.inl (trueSeamMate Γ o f hc hm s).val.1) :=
      enum.injective ((hMs s).trans (enum.apply_symm_apply _).symm)
    refine ⟨s, ?_, ?_⟩
    · rw [hp, enum.apply_symm_apply]
      exact ((hRange s.val.1).subset ⟨_, rfl⟩).1
    · rw [hp, hp, hMs, enum.apply_symm_apply, hmi]
      exact (hNorm s t).symm
  · rintro ⟨s, hx, hy⟩
    have hxR : (p'' x).val ∈ mixedRetainedSide f (klein o) hc A s.val.1 :=
      ⟨hx, (p'' x).property⟩
    obtain ⟨t, ht⟩ := (hRange s.val.1).symm ▸ hxR
    let j := enum.symm (.inl s.val.1)
    let u := (η j).symm t
    have hne : M.mate j ≠ j := by
      intro he
      have hv := hMs s
      rw [he, enum.apply_symm_apply] at hv
      exact trueSeamMate_index_ne Γ o f hc hcompact hm s (Sum.inl.inj hv).symm
    have hmi : M.mate j = enum.symm (.inl (trueSeamMate Γ o f hc hm s).val.1) :=
      enum.injective ((hMs s).trans (enum.apply_symm_apply _).symm)
    refine ⟨j, hne, u, ?_, ?_⟩
    · apply p''.injective
      apply Subtype.ext
      rw [hp, enum.apply_symm_apply]
      change (p'' x).val = allArc (.inl s.val.1) (η j ((η j).symm t))
      rw [Homeomorph.apply_symm_apply]
      exact ht.symm
    · apply p''.injective
      apply Subtype.ext
      rw [hp, hMs, hmi]
      calc
        (p'' y).val = s.val.2⁻¹ • (p'' x).val := hy
        _ = s.val.2⁻¹ • allArc (.inl s.val.1) (η j u) := by
          apply congrArg (fun z : ℍ => s.val.2⁻¹ • z)
          change (p'' x).val = allArc (.inl s.val.1) (η j ((η j).symm t))
          rw [Homeomorph.apply_symm_apply]
          exact ht.symm
        _ = _ := hNorm s u

end WP.Geometry.HyperbolicModel.ConvexDomain

namespace WP.Topology.ActualMixedNormalization
open WP.Geometry.HyperbolicModel.CompleteFiniteType WP.Topology.StandardOrientable
open WP.Geometry.HyperbolicDirichlet.CoreMatching

/-- The entire actual disk characteristic descends to the ORIGINAL X, with exact
point values, once its FULL kernel has been proved to be the real finite generators. -/
theorem exists_matching_pair {n : ℕ} {X : Type} [TopologicalSpace X] [T2Space X]
    (M : FiniteSideMatching n) (hn : 0 < n) (r : C(closedBall (0 : ℂ) 1, X))
    (hsurj : Function.Surjective r)
    (hker : ∀ x y, r x = r y ↔ EqvGen M.relation x y) :
    ∃ E : Quot M.relation ≃ₜ X,
      (∀ x, E (Quot.mk M.relation x) = r x) ∧
      (E '' matchingFreeBoundary M =
        ⋃ j : Fin n, ⋃ (_h : M.mate j = j), range (fun t : I => r (M.arc j t))) ∧
      ∃ g b : ℕ, Nonempty (PairModel X
        (⋃ j : Fin n, ⋃ (_h : M.mate j = j), range (fun t : I => r (M.arc j t))) g b) := by
  let f : Quot M.relation → X := Quot.lift r
    (fun x y h => (hker x y).mpr (EqvGen.rel x y h))
  have hf : Continuous f := continuous_quot_lift _ r.continuous
  have hi : Function.Injective f := by
    intro u v
    induction u using Quot.ind with | _ x =>
    induction v using Quot.ind with | _ y =>
    intro he
    exact Quot.eqvGen_sound ((hker x y).mp he)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨z, hz⟩ := hsurj x
    exact ⟨Quot.mk M.relation z, hz⟩
  let E := (isHomeomorph_iff_continuous_bijective.mpr ⟨hf, hi, hs⟩).homeomorph f
  have hval (x) : E (Quot.mk M.relation x) = r x := rfl
  have hB : E '' matchingFreeBoundary M =
      ⋃ j : Fin n, ⋃ (_h : M.mate j = j), range (fun t : I => r (M.arc j t)) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨j, hwj⟩ := mem_iUnion.mp hw
      obtain ⟨hjFix, hwj'⟩ := mem_iUnion.mp hwj
      obtain ⟨z, hz, rfl⟩ := hwj'
      obtain ⟨t, rfl⟩ := hz
      exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hjFix, t, (hval _).symm⟩⟩
    · intro hx
      obtain ⟨j, hx⟩ := mem_iUnion.mp hx
      obtain ⟨hj, t, ht⟩ := mem_iUnion.mp hx
      exact ⟨Quot.mk M.relation (M.arc j t),
        mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hj, M.arc j t, ⟨t, rfl⟩, rfl⟩⟩,
        (hval _).trans ht⟩
  obtain ⟨g, b, ⟨P⟩⟩ := matching_standard_pair M hn
  refine ⟨E, hval, hB, g, b, ⟨⟨E.symm.trans P.homeomorph, ?_⟩⟩⟩
  intro x
  have hx : x ∈ (⋃ j : Fin n, ⋃ (_h : M.mate j = j),
      range (fun t : I => r (M.arc j t))) ↔ E.symm x ∈ matchingFreeBoundary M := by
    rw [← hB]
    constructor
    · rintro ⟨y, hy, he⟩
      simpa only [← he, E.symm_apply_apply] using hy
    · intro hy
      exact ⟨E.symm x, hy, E.apply_symm_apply x⟩
  exact hx.trans (P.mem_boundary_iff _)

/-- A proved two-way generator correspondence transports every complete chain. -/
theorem equiv_eqvGen_iff {X Y : Type*} (e : X ≃ Y) (R : X → X → Prop)
    (S : Y → Y → Prop) (hstep : ∀ x y, R x y ↔ S (e x) (e y)) (x y : X) :
    EqvGen R x y ↔ EqvGen S (e x) (e y) := by
  constructor
  · intro h
    induction h with
    | rel a b hab => exact EqvGen.rel _ _ ((hstep a b).mp hab)
    | refl a => exact EqvGen.refl _
    | symm _ _ _ ih => exact EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
  · intro h
    have hinv (a b : Y) (hab : S a b) : R (e.symm a) (e.symm b) :=
      (hstep _ _).mpr (by simpa only [e.apply_symm_apply] using hab)
    have H (a b : Y) (hab : EqvGen S a b) : EqvGen R (e.symm a) (e.symm b) := by
      induction hab with
      | rel a b hab => exact EqvGen.rel _ _ (hinv a b hab)
      | refl a => exact EqvGen.refl _
      | symm _ _ _ ih => exact EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact EqvGen.trans _ _ _ ih1 ih2
    simpa only [e.symm_apply_apply] using H (e x) (e y) h

end WP.Topology.ActualMixedNormalization
