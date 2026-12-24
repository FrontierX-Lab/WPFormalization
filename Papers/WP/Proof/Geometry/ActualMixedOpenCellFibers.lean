import Papers.WP.Proof.Topology.FiniteActualArcNativeCW

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric Relation unitInterval _root_.Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.FiniteHalfspaces WP.Geometry.PlanarFaces
open WP.Topology.CyclicArcCircle WP.Topology.FiniteActualArcs

variable (Γ : Subgroup SL(2, ℝ)) [IsCancelSMul Γ ℍ] (C : Set ℍ) (o : ℍ)
variable {ι : Type*} [Finite ι] (f : ι → ℂ →ᴬ[ℝ] ℝ)
variable (hc : klein o ∈ interior (affineRegion f)) (hcompact : IsCompact (affineRegion f))
variable (hInv : Invariant Γ C)
variable (hclosure : closure (klein '' fundamentalDomain Γ C o) = affineRegion f)

include hcompact in
/-- An original cyclic side has at most one nonunit whole-contact matrix. -/
theorem trueSeam_side_injective :
    Function.Injective (fun s : trueCyclicSeamLabels Γ o f hc => s.val.1) := by
  rintro ⟨⟨i, a⟩, ha, hca⟩ ⟨⟨j, b⟩, hb, hcb⟩ he
  change i = j at he
  subst j
  apply Subtype.ext
  change (i, a) = (i, b)
  congr 1
  apply nonunit_labels_eq_of_two_zero_endpoints Γ o a b ha hb
    (orderedAffineVertex f (klein o) hc i)
    (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i))
    (orderedAffineVertex_adjacent_ne f hcompact (klein o) hc i)
  · exact (hca.symm ▸ left_mem_segment ℝ _ _).2
  · exact (hca.symm ▸ right_mem_segment ℝ _ _).2
  · exact (hcb.symm ▸ left_mem_segment ℝ _ _).2
  · exact (hcb.symm ▸ right_mem_segment ℝ _ _).2

include hInv hclosure hcompact in
/-- A fiber over an original open chord is either the same point or the inverse
of the unique actual whole-contact matrix on that SAME original side. -/
theorem open_chord_projection_cases (i : Fin (affineVertices f).card)
    (x y : fundamentalDomain Γ C o)
    (hx : klein x.val ∈ openSegment ℝ (orderedAffineVertex f (klein o) hc i)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)))
    (he : OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val) :
    y.val = x.val ∨ ∃ v : trueCyclicSeamLabels Γ o f hc,
      v.val.1 = i ∧ y.val = v.val.2⁻¹ • x.val := by
  obtain ⟨a, ha, hy⟩ := (fundamental_projection_fiber_contact Γ C o hInv x y).mp
    (Subtype.ext he)
  by_cases h1 : a = 1
  · exact Or.inl (by simpa only [h1, inv_one, one_smul] using hy)
  · have hle := deck_nonpos_on_true_relative_closure Γ C o f hclosure a
    have hzero := (dist_eq_iff_kleinDistanceForm_zero o (a • o) x.val).mp ha.2.2
    have hends := distanceForm_zero_endpoints_of_openSegment o (a • o) _ _ (klein x.val) hx
      (hle _ (orderedAffineVertex_extreme f (klein o) hc i).1)
      (hle _ (orderedAffineVertex_extreme f (klein o) hc (finRotate (affineVertices f).card i)).1)
      hzero
    have hcontact := real_contact_eq_cyclic_chord Γ C o f hc hclosure hcompact i a h1
      hends.1 hends.2
    exact Or.inr ⟨⟨⟨i, a⟩, h1, hcontact⟩, rfl, hy⟩

/-- One genuinely open parameter removes both exceptional endpoint cyclic fibers. -/
theorem cyclicFiber_open_right {α : Type*} (τ : Equiv.Perm α) {a b : α} {s t : I}
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (h : CyclicFiber τ (a, s) (b, t)) :
    a = b ∧ s = t := by
  rcases h with h | h | h
  · exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · have hh := congrArg Subtype.val h.2.1
    exact (ne_of_gt ht0 hh).elim
  · have hh := congrArg Subtype.val h.2.1
    exact (ne_of_lt ht1 hh).elim

variable (A : Set ℍ) (hAD : A ⊆ fundamentalDomain Γ C o)
variable (P : MixedIdealIndex f (klein o) hc → SL(2, ℝ))
variable (w : MixedIdealIndex f (klein o) hc → ℝ) (δ : ℝ)
variable (hw : ∀ i, w i ≠ 0) (hδ : 0 < δ)
variable (hsub : affineRegion f ⊆ closedBall (0 : ℂ) 1)
variable (hArcA : ∀ a t, (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a t ∈ A)
variable (hfib : ∀ a b : MixedBoundaryPiece f (klein o) hc × I,
  (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a.1 a.2 = (mixedBoundaryArc f (klein o) hc P
    w δ hw hδ hsub) b.1 b.2 → CyclicFiber (mixedBoundaryNext f (klein o) hc) a b)
variable (hopen : ∀ i (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
  klein ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl i) t) ∈ openSegment ℝ
    (orderedAffineVertex f (klein o) hc i)
    (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card i)))
variable (hm : ∀ s : trueCyclicSeamLabels Γ o f hc,
  ∃ j : Fin (affineVertices f).card,
    closedRelativeDeckContact Γ o f s.val.2⁻¹ = segment ℝ
      (orderedAffineVertex f (klein o) hc j)
      (orderedAffineVertex f (klein o) hc (finRotate (affineVertices f).card j)))
variable (hnorm : ∀ v : trueCyclicSeamLabels Γ o f hc,
  ∃ Ψ : I ≃ₜ I, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧
    ∀ t : I, v.val.2⁻¹ • (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl v.val.1) t =
      (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl (trueSeamMate Γ o f hc hm v).val.1)
        (Ψ t))
variable (hfree : ∀ i (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 →
  ∀ y ∈ fundamentalDomain Γ C o,
    OrbitSurface.projection Γ ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inr i) t) =
      OrbitSurface.projection Γ y → (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inr i) t
      = y)
variable {K : Type} [TopologicalSpace K] (q : C(A, K))
variable (hq : ∀ x y : A, q x = q y ↔
  OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val)

include hcompact in
theorem trueSeamMate_index_ne (v : trueCyclicSeamLabels Γ o f hc) :
    (trueSeamMate Γ o f hc hm v).val.1 ≠ v.val.1 := by
  intro he
  exact trueSeamMate_ne_self Γ o f hc hm v
    (trueSeam_side_injective Γ o f hc hcompact he)

include hInv hclosure hcompact hAD hfib hopen hm hnorm hfree hq in
/-- ALL closed/open projected parameters are identical or the precise common true mate
with its actual inverse-matrix interval transport. Endpoints cannot enter an open cell. -/
theorem mixed_closed_open_fibers (a b : MixedBoundaryPiece f (klein o) hc) (s t : I)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) (he : (projectArc A (mixedBoundaryArc f (klein o) hc P
      w δ hw hδ hsub) hArcA q) a s = (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ
      hsub) hArcA q) b t) :
    (a = b ∧ s = t) ∨
    ∃ v : trueCyclicSeamLabels Γ o f hc,
      a = .inl (trueSeamMate Γ o f hc hm v).val.1 ∧ b = .inl v.val.1 ∧
      ∃ Ψ : I ≃ₜ I, StrictAnti Ψ ∧ Ψ 0 = 1 ∧ Ψ 1 = 0 ∧ s = Ψ t ∧
        ∀ u : I, (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) hArcA q) (.inl
          (trueSeamMate Γ o f hc hm v).val.1) (Ψ u) = (projectArc A (mixedBoundaryArc f (klein o)
          hc P w δ hw hδ hsub) hArcA q) (.inl v.val.1) u := by
  have hp : OrbitSurface.projection Γ ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) b t) =
    OrbitSurface.projection Γ ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a s) :=
    ((hq _ _).mp he).symm
  cases b with
  | inr i =>
    have hy := hfree i t ht0 ht1 _ (hAD (hArcA a s)) hp
    exact Or.inl (cyclicFiber_open_right (mixedBoundaryNext f (klein o) hc) ht0 ht1 (hfib (a, s)
      (.inr i, t) hy.symm))
  | inl i =>
    obtain hsame | ⟨v, hvi, hvalue⟩ := open_chord_projection_cases Γ C o f hc hcompact
      hInv hclosure i ⟨(mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl i) t, hAD (hArcA
        (.inl i) t)⟩
      ⟨(mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a s, hAD (hArcA a s)⟩ (hopen i t ht0
        ht1) hp
    · exact Or.inl (cyclicFiber_open_right (mixedBoundaryNext f (klein o) hc) ht0 ht1 (hfib (a, s)
      (.inl i, t) hsame))
    · obtain ⟨Ψ, hΨ, h0, h1, htrans⟩ := hnorm v
      have hvt : v.val.2⁻¹ • (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl i) t =
          (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) (.inl (trueSeamMate Γ o f hc hm
            v).val.1) (Ψ t) := by
        simpa only [hvi] using htrans t
      have hy : (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a s = (mixedBoundaryArc f
        (klein o) hc P w δ hw hδ hsub) (.inl (trueSeamMate Γ o f hc hm v).val.1) (Ψ t) :=
        hvalue.trans hvt
      have hpt := (interval_open_iff Ψ h0 h1 t).mpr ⟨ht0, ht1⟩
      have hab := cyclicFiber_open_right (mixedBoundaryNext f (klein o) hc) hpt.1 hpt.2
        (hfib (a, s) (.inl (trueSeamMate Γ o f hc hm v).val.1, Ψ t) hy)
      refine Or.inr ⟨v, hab.1, by rw [hvi], Ψ, hΨ, h0, h1, hab.2, ?_⟩
      intro u
      apply (hq _ _).mpr
      change OrbitSurface.projection Γ
        (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub
          (.inl (trueSeamMate Γ o f hc hm v).val.1) (Ψ u)) =
        OrbitSurface.projection Γ
          (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub (.inl v.val.1) u)
      rw [← htrans u, OrbitSurface.projection_smul]

include hInv hclosure hcompact hAD hfib hopen hm hnorm hfree hq in
/-- The actual raw projected arcs satisfy all native closed/open separation conditions. -/
theorem mixed_native_arc_properties :
    (∀ a (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → (projectArc A (mixedBoundaryArc f (klein o) hc P w
      δ hw hδ hsub) hArcA q) a s = (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ
      hsub) hArcA q) a t → s = t) ∧
    (∀ a b (s t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → (projectArc A (mixedBoundaryArc f (klein o) hc P
      w δ hw hδ hsub) hArcA q) a s = (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ
      hsub) hArcA q) b t →
      (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) hArcA q) a '' Ioo (0 : I) 1
        = (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) hArcA q) b '' Ioo (0 :
        I) 1) ∧
    (∀ a (t : I), 0 < (t : ℝ) → (t : ℝ) < 1 → (projectArc A (mixedBoundaryArc f (klein o) hc P w δ
      hw hδ hsub) hArcA q) a t ∉ range (fun b => (projectArc A (mixedBoundaryArc f (klein o) hc P
      w δ hw hδ hsub) hArcA q) b 0)) := by
  have H := mixed_closed_open_fibers Γ C o f hc hcompact hInv hclosure A hAD P w δ hw hδ
    hsub hArcA hfib hopen hm hnorm hfree q hq
  refine ⟨?_, ?_, ?_⟩
  · intro a s t ht0 ht1 he
    rcases H a a s t ht0 ht1 he with h | ⟨v, ha, hb, Ψ, _⟩
    · exact h.2
    · exact (trueSeamMate_index_ne Γ o f hc hcompact hm v
        (Sum.inl.inj (ha.symm.trans hb))).elim
  · intro a b s t ht0 ht1 he
    rcases H a b s t ht0 ht1 he with h | ⟨v, ha, hb, Ψ, _hΨ, h0, h1, _hs, htrans⟩
    · rw [h.1]
    · rw [ha, hb]
      exact open_images_of_transport _ _ Ψ h0 h1 htrans
  · intro b t ht0 ht1
    rintro ⟨a, he⟩
    rcases H a b 0 t ht0 ht1 he with h | ⟨v, _ha, _hb, Ψ, _hΨ, h0, h1, hs, _⟩
    · have hh := congrArg Subtype.val h.2
      exact (ne_of_gt ht0 hh.symm).elim
    · have ht := (interval_open_iff Ψ h0 h1 t).mpr ⟨ht0, ht1⟩
      exact (ne_of_gt ht.1 hs.symm).elim

variable (hAc : IsClosed A)
variable (hsat : ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
  OrbitSurface.projection Γ x = OrbitSurface.projection Γ y → x ∈ A → y ∈ A)
variable (hcover : ⋃ a, range ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a) = frontier A)
variable (hjoin : ∀ a, (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 1 = (mixedBoundaryArc
  f (klein o) hc P w δ hw hδ hsub) ((mixedBoundaryNext f (klein o) hc) a) 0)

include hInv hclosure hcompact hAD hArcA hfib hopen hm hnorm hfree hq hAc hsat hcover hjoin in
/-- The REAL upstairs finite endpoint set is orbit-saturated in the entire original D.
This is a point statement, not the trivial preservation of its projected values. -/
theorem actual_endpoints_projection_saturated :
    ∀ x ∈ fundamentalDomain Γ C o, ∀ y ∈ fundamentalDomain Γ C o,
      OrbitSurface.projection Γ x = OrbitSurface.projection Γ y →
        x ∈ range (fun a => (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0) → y ∈ range
          (fun a => (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0) := by
  have hno := (mixed_native_arc_properties Γ C o f hc hcompact hInv hclosure A hAD
    P w δ hw hδ hsub hArcA hfib hopen hm hnorm hfree q hq).2.2
  intro x hx y hy hp hxend
  obtain ⟨a, rfl⟩ := hxend
  have hxF : (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0 ∈ frontier A := by
    rw [← hcover]
    exact mem_iUnion.mpr ⟨a, 0, rfl⟩
  have hyA := hsat _ hx _ hy hp (hArcA a 0)
  have hyF := cut_frontier_saturated Γ o C A hAD hsat hAc _ hx _ hy hp hxF
  rw [← hcover] at hyF
  obtain ⟨b, u, hu⟩ := mem_iUnion.mp hyF
  by_cases hu0 : u = 0
  · exact ⟨b, hu0 ▸ hu⟩
  by_cases hu1 : u = 1
  · refine ⟨(mixedBoundaryNext f (klein o) hc) b, ?_⟩
    exact (hjoin b).symm.trans (hu1 ▸ hu)
  have huopen : u ∈ Ioo (0 : I) 1 :=
    ⟨lt_of_le_of_ne (show (0 : I) ≤ u from u.property.1) (Ne.symm hu0),
      lt_of_le_of_ne (show u ≤ (1 : I) from u.property.2) hu1⟩
  have he : (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) hArcA q) b u =
    (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) hArcA q) a 0 := (hq _ _).mpr
    (by
    change OrbitSurface.projection Γ ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) b u) =
      OrbitSurface.projection Γ ((mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0)
    rw [hu]
    exact hp.symm)
  exact (hno b u huopen.1 huopen.2 ⟨a, he.symm⟩).elim

include hInv hclosure hcompact hAD hArcA hfib hopen hm hnorm hfree hq hAc hsat hcover hjoin in
/-- Every original step and every complete finite side chain preserves REAL endpoints. -/
theorem actual_endpoints_sideEqv_closed (x y : A)
    (h : EqvGen (cutSideStep Γ o f hc A) x y)
    (hx : x.val ∈ range (fun a => (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0)) : y.val
      ∈ range (fun a => (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub) a 0) := by
  have hp : OrbitSurface.projection Γ x.val = OrbitSurface.projection Γ y.val := by
    clear hx
    induction h with
    | rel a b hab => exact cutSideStep_projection Γ o f hc A hab
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact actual_endpoints_projection_saturated Γ C o f hc hcompact hInv hclosure A hAD
    P w δ hw hδ hsub hArcA hfib hopen hm hnorm hfree q hq hAc hsat hcover hjoin
    x.val (hAD x.property) y.val (hAD y.property) hp hx

include hInv hclosure hcompact hAD hfib hopen hm hnorm hfree hq hAc hcover hjoin in
/-- A genuine finite native graph CW on the SAME original characteristic frontier image.
Every native constructor hypothesis is proved above on these actual mixed arcs. -/
theorem exists_actual_mixed_frontier_cw [T2Space K] :
    ∃ c : CWComplex (range (WP.Geometry.HyperbolicModel.FiniteCut.cutBoundaryMap A hAc q)),
      (let _ : CWComplex (range (WP.Geometry.HyperbolicModel.FiniteCut.cutBoundaryMap A hAc q)) :=
        c;
        RelCWComplex.Finite (range (WP.Geometry.HyperbolicModel.FiniteCut.cutBoundaryMap A hAc
          q))) ∧
      (∀ n : ℕ, 2 ≤ n → IsEmpty (c.cell n)) ∧
      ∃ (v : range (fun a => (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)
        hArcA q) a 0) ≃ c.cell 0)
        (e : range (fun a => (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)
          hArcA q) a '' Ioo (0 : I) 1) ≃ c.cell 1),
        (∀ x : range (fun a => (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)
          hArcA q) a 0), c.map 0 (v x) ![] = x.val) ∧
        ∀ j : range (fun a => (projectArc A (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)
          hArcA q) a '' Ioo (0 : I) 1), ∀ t : I,
          c.map 1 (e j) ![2 * (t : ℝ) - 1] = (projectArc A (mixedBoundaryArc f (klein o) hc P w δ
            hw hδ hsub) hArcA q) j.property.choose t := by
  let arc := (mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)
  let Q := projectArc A arc hArcA q
  have hprops := mixed_native_arc_properties Γ C o f hc hcompact hInv hclosure A hAD
    P w δ hw hδ hsub hArcA hfib hopen hm hnorm hfree q hq
  have hcov : ⋃ a, range (Q a) =
      range (WP.Geometry.HyperbolicModel.FiniteCut.cutBoundaryMap A hAc q) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, t, rfl⟩ := mem_iUnion.mp hz
      have hF : arc a t ∈ frontier A := by
        rw [← hcover]
        exact mem_iUnion.mpr ⟨a, t, rfl⟩
      exact ⟨⟨arc a t, hF⟩, rfl⟩
    · rintro ⟨y, he⟩
      have hy : y.val ∈ ⋃ a, range (arc a) := hcover.symm ▸ y.property
      obtain ⟨a, t, ht⟩ := mem_iUnion.mp hy
      refine mem_iUnion.mpr ⟨a, t, ?_⟩
      exact (congrArg q (Subtype.ext ht)).trans he
  apply exists_finite_actual_arc_cw _ Q (mixedBoundaryNext f (klein o) hc)
    (continuous_projectArc A arc hArcA q
      (continuous_mixedBoundaryArc f (klein o) hc P w δ hw hδ hsub)) _
    hprops.1 hprops.2.1 hprops.2.2 hcov
  intro a
  exact congrArg q (Subtype.ext (hjoin a))


end WP.Geometry.HyperbolicModel.ConvexDomain
