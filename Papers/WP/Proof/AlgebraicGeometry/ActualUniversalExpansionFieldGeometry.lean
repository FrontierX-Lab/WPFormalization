import Papers.WP.Proof.AlgebraicGeometry.ActualUniversalExpansionBaseChange

/-! The actual geometric expansion either is unchanged or contracts the marked component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K]

private abbrev k₀ := IsLocalRing.closedPoint K

/-- The attached line transports with the two curves, including its two specialization
conditions and the selected interior point. -/
theorem ActualCanonicalExceptionalLine.transport
    {E X E' X' : Scheme.{0}} {c : E ⟶ X} {c' : E' ⟶ X'}
    {t : Spec (CommRingCat.of K) ⟶ X} {m : Spec (CommRingCat.of K) ⟶ E}
    {t' : Spec (CommRingCat.of K) ⟶ X'} {m' : Spec (CommRingCat.of K) ⟶ E'}
    (L : ActualCanonicalExceptionalLine c t m)
    (a : E ⟶ E') (b : X ⟶ X') [IsIso a] [IsIso b]
    (hc : a ≫ c' = c ≫ b) (hm : m ≫ a = m') (ht : t ≫ b = t') :
    Nonempty (ActualCanonicalExceptionalLine c' t' m') := by
  subst m' t'
  have H : IsPullback a c c' b := IsPullback.of_horiz_isIso ⟨hc⟩
  have he (x : E) : c' (a x) = (t ≫ b) k₀ ↔ c x = t k₀ := by
    rw [← Scheme.Hom.comp_apply, hc, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    exact b.homeomorph.injective.eq_iff
  have hA : Set.MapsTo a (c ⁻¹' ({t k₀} : Set X)ᶜ) (c' ⁻¹' ({(t ≫ b) k₀} : Set X')ᶜ) :=
    fun x h hx => h ((he x).mp hx)
  refine ⟨⟨L.j ≫ a, L.cartesian.paste_horiz H, L.r, L.hr, ?_, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, L.mark]
  · exact a.homeomorph.isOpenMap.mapsTo_interior
      (show Set.MapsTo a (c ⁻¹' ({t k₀} : Set X)) (c' ⁻¹' ({(t ≫ b) k₀} : Set X')) from
        fun x h => (he x).mpr h) L.interiorMark
  · rw [← Category.assoc]
    have h := map_mem_closure a.continuous L.zeroAttachment hA
    exact h
  · rw [← Category.assoc]
    have h := map_mem_closure a.continuous L.infinityAttachment hA
    exact h

/-- Its image is precisely the irreducible component through the new mark. -/
theorem ActualCanonicalExceptionalLine.component
    {E X : Scheme.{0}} {c : E ⟶ X}
    {t : Spec (CommRingCat.of K) ⟶ X} {m : Spec (CommRingCat.of K) ⟶ E}
    (L : ActualCanonicalExceptionalLine c t m) [IsClosedImmersion t] (hm : m ≫ c = t) :
    Set.range L.j = irreducibleComponent (m k₀) := by
  have hr : Set.range t = {t k₀} :=
    Set.range_eq_singleton fun y => congrArg t (Subsingleton.elim y k₀)
  have hz : c (m k₀) = t k₀ :=
    congrArg (fun w : Spec (CommRingCat.of K) ⟶ X => w k₀) hm
  have hClosed : IsClosed (c ⁻¹' ({c (m k₀)} : Set X)) := by
    rw [hz, ← hr]
    exact t.isClosedEmbedding.isClosed_range.preimage c.continuous
  have hIrr : IsIrreducible (c ⁻¹' ({c (m k₀)} : Set X)) := by
    rw [hz]
    exact L.irreducible
  have hInt : m k₀ ∈ interior (c ⁻¹' ({c (m k₀)} : Set X)) := by
    rw [hz]
    exact L.interiorMark
  have H := (exceptional_is_unique_component c (m k₀) hClosed hIrr hInt).2 _
    (irreducibleComponent_mem_irreducibleComponents _) mem_irreducibleComponent
  rw [L.range_eq, ← hz]
  exact H.symm

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [S.IsSeparated] {g : ℕ}
    (F : StableMarkedCurveFamily S g 0)

private abbrev p := F.prestable.projection
private abbrev q := pullback.snd (p F) (p F)
private abbrev d := pullback.diagonal (p F)
private abbrev m := stableUnpointedUniversalCanonicalMark F
private abbrev Q := stableUnpointedUniversalDiagonalProj_toNewPoint F

local instance fieldGeometryStableProper : IsProper (p F) := F.prestable.proper
local instance fieldGeometryCurveNoetherian : IsLocallyNoetherian F.prestable.curve :=
  LocallyOfFiniteType.isLocallyNoetherian (p F)
local instance fieldGeometryProductNoetherian : IsLocallyNoetherian (pullback (p F) (p F)) :=
  LocallyOfFiniteType.isLocallyNoetherian (q F)
local instance fieldGeometryCurveSeparated : F.prestable.curve.IsSeparated := by
  constructor
  have h : IsSeparated (p F ≫ terminal.from S) := inferInstance
  rwa [terminal.comp_from] at h
local instance fieldGeometryProductSeparated : (pullback (p F) (p F)).IsSeparated := by
  constructor
  have h : IsSeparated (q F ≫ terminal.from F.prestable.curve) := inferInstance
  rwa [terminal.comp_from] at h

variable (t : Spec (CommRingCat.of K) ⟶ F.prestable.curve)

private abbrev φ := actualPullbackUniversalSectionContraction F t
private abbrev old := actualPullbackUniversalOriginalSection F t
private abbrev newMark := (actualMarkedFamilyOfUniversalSection F t).prestable.marks 0

/-- The geometric contraction is a scheme isomorphism in the singleton-fibre case.
Otherwise it has an actual Cartesian exceptional projective line through the mark. -/
theorem actualPullbackUniversalSectionContraction_fieldGeometry [IsAlgClosed K] :
    IsIso (φ F t) ∨ Nonempty (ActualCanonicalExceptionalLine (φ F t) (old F t) (newMark F t)) := by
  let G := cartesianStableFamily F (p F)
  let _ : Flat (q F) := G.prestable.flat
  have H := actualMarkedContraction_chartAt (q F) (d F) (pullback.diagonal_snd (p F)) (m F)
    (stableUnpointedUniversalCanonicalMark_contracts F)
    (fun L _ v => (G.prestable.geometricFibres L v).nodal)
    (stableUnpointedUniversalDiagonal_lineNeighbourhood_exists F)
    (stableUnpointedUniversalCanonicalMark_restrict F) (t k₀)
  rcases actualCanonicalMarkedContraction_fieldGeometry (q F) (d F)
    (pullback.diagonal_snd (p F)) (m F) (stableUnpointedUniversalCanonicalMark_contracts F) t H
    with hi | hl
  · left
    let _ : Epi (φ F t) := actualPullbackUniversalSectionContraction_epi F t
    obtain ⟨u, hu, _⟩ := actualPullbackUniversalSectionContraction_existsUnique_desc F t (𝟙 _)
      (fun _ _ h => congrArg _ (hi h))
    refine ⟨u, hu, ?_⟩
    apply (cancel_epi (φ F t)).mp
    change φ F t ≫ u = 𝟙 _ at hu
    rw [← Category.assoc, hu, Category.id_comp, Category.comp_id]
  · exact Or.inr hl

private theorem field_off_mark
    (x y : (actualMarkedFamilyOfUniversalSection F t).prestable.curve)
    (he : φ F t x = φ F t y) (hx : φ F t x ≠ old F t k₀) : x = y := by
  exact actualIdealDualContraction_fibre_eq_off_support (d F).ker (q F) t x y he
    (fun h => hx ((actualContractionOriginalFieldMark_mem_support_iff (q F) (d F)
      (pullback.diagonal_snd (p F)) t (φ F t x)).mp h))

omit [IsLocallyNoetherian S] [S.IsSeparated] in
private theorem reindex {T : Scheme.{0}} (v w : T ⟶ S) (h : v = w) :
    ∃ e : pullback (p F) v ≅ pullback (p F) w,
      e.hom ≫ pullback.fst (p F) w = pullback.fst (p F) v ∧
      e.hom ≫ pullback.snd (p F) w = pullback.snd (p F) v := by
  subst w
  exact ⟨Iso.refl _, Category.id_comp _, Category.id_comp _⟩

variable (s : S ⟶ F.prestable.curve) (hs : s ≫ p F = 𝟙 S)
    (y : Spec (CommRingCat.of K) ⟶ S)

private abbrev A := actualMarkedFamilyOfUniversalSection F s
private abbrev u := (A F s).prestable.projection
private abbrev B := cartesianStableFamily (A F s) y
private abbrev z := (B F s y).prestable.marks 0
private abbrev w := actualContractionBaseChangedMark (p F) s hs y
private abbrev c := actualUniversalExpansionBaseChange F s hs y
private abbrev e := iteratedPullbackIso (Q F) s y

set_option maxHeartbeats 2400000 in
-- Compare the iterated pullback and the supplied section on both projections.
private theorem comparison :
    ∃ i : pullback (q F) (y ≫ s) ≅ pullback (p F) y,
      (e F s y).inv ≫ c F s hs y = φ F (y ≫ s) ≫ i.hom ∧
      newMark F (y ≫ s) ≫ (e F s y).inv = z F s y ∧ old F (y ≫ s) ≫ i.hom = w F s hs y := by
  obtain ⟨r, hr, hr'⟩ := reindex F ((y ≫ s) ≫ p F) y
    (by rw [Category.assoc, hs, Category.comp_id])
  let i := iteratedPullbackIso (p F) (p F) (y ≫ s) ≪≫ r
  have h : c F s hs y = (e F s y).hom ≫ φ F (y ≫ s) ≫ i.hom := by
    apply pullback.hom_ext
    · rw [c, actualUniversalExpansionBaseChange, pullback.lift_fst]
      unfold i φ e actualUniversalExpansionToOriginal actualUniversalSectionContraction
      simp only [Iso.trans_hom, Category.assoc, hr, iteratedPullbackIso_fst,
        actualPullbackUniversalSectionContraction_fst_assoc, iteratedPullbackIso_fst_assoc]
      rfl
    · rw [c, actualUniversalExpansionBaseChange, pullback.lift_snd]
      unfold i φ e
      simp only [Iso.trans_hom, Category.assoc, hr', iteratedPullbackIso_snd,
        actualPullbackUniversalSectionContraction_snd]
      exact (iteratedPullbackIso_snd (Q F) s y).symm
  have hc : (e F s y).inv ≫ c F s hs y = φ F (y ≫ s) ≫ i.hom := by
    rw [h, Iso.inv_hom_id_assoc]
  let P := (stableUnpointedUniversalStableMarkedFamily F).prestable
  have hm : newMark F (y ≫ s) ≫ (e F s y).inv = z F s y :=
    (iteratedCartesianMarkedIso P.projection s y P.marks P.section_eq).symm.marks 0
  refine ⟨i, hc, hm, ?_⟩
  rw [← show newMark F (y ≫ s) ≫ φ F (y ≫ s) = old F (y ≫ s) from
        actualPullbackUniversalSectionContraction_mark F (y ≫ s),
      Category.assoc, ← hc, ← Category.assoc, hm]
  exact actualUniversalExpansionBaseChange_mark F s hs y

set_option maxHeartbeats 2400000 in
-- Transport the actual Cartesian line before identifying its point fibre.
/-- After every geometric base change the expansion is invertible or else has
a projective line with both attachments, and identifies exactly the pairs on
the irreducible component containing the new mark, leaving all other points distinct. -/
theorem actualUniversalExpansionBaseChange_fieldGeometry [IsAlgClosed K] :
    IsIso (c F s hs y) ∨
      (Nonempty (ActualCanonicalExceptionalLine (c F s hs y) (w F s hs y) (z F s y)) ∧
        ∀ x x', c F s hs y x = c F s hs y x' ↔ x = x' ∨
          x ∈ irreducibleComponent (z F s y k₀) ∧ x' ∈ irreducibleComponent (z F s y k₀)) := by
  obtain ⟨i, hc, hm, ht⟩ := comparison F s hs y
  rcases actualPullbackUniversalSectionContraction_fieldGeometry F (y ≫ s) with h | hl
  · left
    have he : c F s hs y = (e F s y).hom ≫ φ F (y ≫ s) ≫ i.hom := by
      rw [← hc, Iso.hom_inv_id_assoc]
    rw [he]
    infer_instance
  · right
    obtain ⟨L⟩ := hl
    obtain ⟨J⟩ := L.transport (e F s y).inv i.hom hc hm ht
    refine ⟨⟨J⟩, ?_⟩
    let _ : IsProper (pullback.snd (p F) y) := inferInstance
    let _ : IsClosedImmersion (w F s hs y) :=
      isClosedImmersion_of_comp_eq_id (pullback.snd (p F) y) (w F s hs y) (pullback.lift_snd _ _ _)
    have hJ : irreducibleComponent (z F s y k₀) =
        (c F s hs y) ⁻¹' ({w F s hs y k₀} : Set _) :=
      (J.component (actualUniversalExpansionBaseChange_mark F s hs y)).symm.trans J.range_eq
    intro x x'
    rw [hJ]
    change _ ↔ x = x' ∨ c F s hs y x = w F s hs y k₀ ∧ c F s hs y x' = w F s hs y k₀
    constructor
    · intro hxx
      by_cases hx : c F s hs y x = w F s hs y k₀
      · exact Or.inr ⟨hx, hxx.symm.trans hx⟩
      left
      obtain ⟨v, rfl⟩ := (e F s y).inv.surjective x
      obtain ⟨v', rfl⟩ := (e F s y).inv.surjective x'
      have hv (b : (actualMarkedFamilyOfUniversalSection F (y ≫ s)).prestable.curve) :
          c F s hs y ((e F s y).inv b) = i.hom (φ F (y ≫ s) b) :=
        congrArg (fun a : _ ⟶ pullback (p F) y => a b) hc
      rw [hv, hv] at hxx
      rw [hv, ← ht, Scheme.Hom.comp_apply] at hx
      exact congrArg (e F s y).inv (field_off_mark F (y ≫ s) v v' (i.hom.homeomorph.injective hxx)
        (fun h => hx (congrArg i.hom h)))
    · rintro (rfl | ⟨hx, hx'⟩)
      · rfl
      · exact hx.trans hx'.symm

end WP.AlgebraicGeometry.MarkedCurves
