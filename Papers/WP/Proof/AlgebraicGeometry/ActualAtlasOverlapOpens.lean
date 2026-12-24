import Papers.WP.Proof.AlgebraicGeometry.ActualBaseChangedOpenOverlapIsoDescent
import Papers.WP.Proof.AlgebraicGeometry.ActualAtlasCoverComparison

/-! The actual pair intersections of an affine cover are compact chart
opens, so these opens descend together to one finite stage. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves

variable {X S T : Scheme.{0}} (U : X.OpenCover.{0}) {A : U.I₀ → Scheme.{0}}
  (p : ∀ j, A j ⟶ S) (q : T ⟶ S) (e : ∀ j, U.X j ≅ pullback q (p j))

/-- The image of an actual pair intersection in its first scalar chart. -/
def actualAtlasOverlapOpen (j k : U.I₀) : (pullback q (p j)).Opens :=
  (pullback.fst (U.f j) (U.f k) ≫ (e j).hom).opensRange

theorem actualAtlasOverlapOpen_self (j : U.I₀) :
    actualAtlasOverlapOpen U p q e j j = ⊤ := by
  let f := pullback.fst (U.f j) (U.f j) ≫ (e j).hom
  have _ : IsIso f := by unfold f; infer_instance
  exact Scheme.Hom.opensRange_of_isIso f

/-- The original schematic overlap is the literal preimage open on its
first chart, whenever the finite-stage open has the stated pullback. -/
def actualAtlasOverlapOpenIso (j k : U.I₀) (W : (pullback q (p j)).Opens)
    (h : W = actualAtlasOverlapOpen U p q e j k) :
    pullback (U.f j) (U.f k) ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq (pullback.fst (U.f j) (U.f k) ≫ (e j).hom) W.ι
    (by rw [Scheme.Opens.range_ι, h]; rfl)

@[reassoc (attr := simp)]
theorem actualAtlasOverlapOpenIso_hom_ι (j k : U.I₀) (W : (pullback q (p j)).Opens)
    (h : W = actualAtlasOverlapOpen U p q e j k) :
    (actualAtlasOverlapOpenIso U p q e j k W h).hom ≫ W.ι =
      pullback.fst (U.f j) (U.f k) ≫ (e j).hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

variable {I : Type} [Category.{0} I] [IsCofiltered I]
  (D : I ⥤ Scheme.{0}) (t : D ⟶ (Functor.const I).obj S)
  (c : Cone D) (q₀ : c.pt ⟶ S) (h₀ : ∀ i, c.π.app i ≫ t.app i = q₀)

private abbrev P {Y : Scheme.{0}} (f : Y ⟶ S) := actualBaseChangedAffineTransitionDiagram D t f
private abbrev C {Y : Scheme.{0}} (f : Y ⟶ S) :=
  actualBaseChangedAffineTransitionCone D t f c q₀ h₀

/-- The complete finite family of actual overlap opens descends to the
same stage. Each diagonal open can be chosen to be literally the whole
chart at that stage. -/
theorem exists_finiteActualAtlasOverlapOpens_at_stage
    [Finite U.I₀] [∀ {i j : I} (u : i ⟶ j), IsAffineHom (D.map u)]
    [∀ j k, CompactSpace ↥(pullback (U.f j) (U.f k))]
    [∀ i j, CompactSpace ↥(pullback (t.app i) (p j))]
    (hc : IsLimit c) (E : ∀ j, U.X j ≅ pullback q₀ (p j)) :
    ∃ i : I, ∃ W : ∀ j, U.I₀ → (pullback (t.app i) (p j)).Opens,
      (∀ j, W j j = ⊤) ∧ ∀ j k,
        IsCompact (W j k : Set (pullback (C := Scheme) (t.app i) (p j))) ∧
        (C D t c q₀ h₀ (p j)).π.app i ⁻¹ᵁ W j k = actualAtlasOverlapOpen U p q₀ E j k := by
  classical
  let J := U.I₀ × U.I₀
  let P' (x : J) := P D t (p x.1)
  let C' (x : J) := C D t c q₀ h₀ (p x.1)
  have hc' (x : J) : IsLimit (C' x) :=
    actualBaseChangedAffineTransitionCone_isLimit D t (p x.1) c q₀ h₀ hc
  let V (x : J) : (C' x).pt.Opens := actualAtlasOverlapOpen U p q₀ E x.1 x.2
  have hV (x : J) : IsCompact (V x : Set (C' x).pt) := by
    exact isCompact_range (pullback.fst (U.f x.1) (U.f x.2) ≫ (E x.1).hom).continuous
  have _ (x : J) {i j : I} (u : i ⟶ j) : IsAffineHom ((P' x).map u) :=
    inferInstanceAs (IsAffineHom ((P D t (p x.1)).map u))
  obtain ⟨i, W, hW⟩ := exists_finiteCompactOpens_descend_on_affineTransitionLimit P' C' hc' V hV
  let W' (j k : U.I₀) : (pullback (t.app i) (p j)).Opens :=
    if j = k then ⊤ else W (j, k)
  refine ⟨i, W', fun j ↦ by simp [W'], fun j k ↦ ?_⟩
  by_cases hjk : j = k
  · subst k
    have h : W' j j = ⊤ := by simp [W']
    rw [h, Scheme.Hom.preimage_top, actualAtlasOverlapOpen_self]
    exact ⟨isCompact_univ, rfl⟩
  · simpa [W', hjk] using hW (j, k)

end WP.AlgebraicGeometry.MarkedCurves
