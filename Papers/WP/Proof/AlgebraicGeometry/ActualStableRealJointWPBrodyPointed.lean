import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPBrodyFibre

/-! Stable marked models of the punctured normalization components. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody

local notation:max "pt " K:max => Spec (CommRingCat.of K)
local notation "k₀" => Spec (CommRingCat.of ℂ)
variable {X : Scheme.{0}} {g n : ℕ}

variable (q : X ⟶ k₀) [SmoothOfRelativeDimension 1 q]
    (P : PrestableFieldFibre q g) (s : Fin n → Point X) (hs : ∀ i, s i ≫ q = 𝟙 _)
    (hi : Function.Injective s) (hn : 0 < n)

omit [SmoothOfRelativeDimension 1 q] in
theorem distinct_points {x y : Point X} (hx : x ≫ q = 𝟙 _) (hy' : y ≫ q = 𝟙 _) (hn : x ≠ y)
    [IsProper q] : Disjoint (Set.range x) (Set.range y) := by
  let _ : IsClosedImmersion x := isClosedImmersion_of_comp_eq_id q _ hx
  let _ : IsClosedImmersion y := isClosedImmersion_of_comp_eq_id q _ hy'
  let _ : Subsingleton ↥k₀ :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField ℂ)
  apply Set.disjoint_left.mpr
  rintro z ⟨u, rfl⟩ hy
  have h : Set.range x ⊆ Set.range y := by
    rintro _ ⟨v, rfl⟩
    rw [show v = u from Subsingleton.elim _ _]
    exact hy
  obtain ⟨a, ha⟩ := reducedClosedImmersion_exists_lift_of_range_subset x y h
  have he : a = 𝟙 k₀ := by
    have h' := congrArg (fun b => b ≫ q) ha
    simpa only [Category.assoc, hy', hx, Category.comp_id] using h'
  rw [he, Category.id_comp] at ha
  exact hn ha.symm

def pointed : PointedPrestableFamily k₀ g n where
  curve := X
  projection := q
  proper := P.proper
  flat := inferInstance
  lfp := by let _ := SmoothOfRelativeDimension.smooth 1 q; infer_instance
  connected := by
    refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr ?_⟩
    intro K _ y
    let a := s ⟨0,hn⟩
    let b := pullback.lift (y ≫ a) (𝟙 _) (show (y ≫ a) ≫ q = (𝟙 _) ≫ y by
      rw [Category.assoc,show a ≫ q = _ from hs _,Category.id_comp,Category.comp_id])
    let _ : Nonempty ↥(pullback q y) := ⟨b (IsLocalRing.closedPoint K)⟩
    exact actualFieldScheme_connected_of_groundConstants_surjective _
      (field_extension q P a (hs _) y).constants.surjective
  reduced := geometricallyReduced_of_actualNodalFieldFibres q (smooth_fibres q)
  geometricFibres K _ y := field_extension q P _ (hs ⟨0,hn⟩) y
  marks := s
  section_eq := hs
  disjoint := by
    let _ := P.proper
    exact fun {_ _} h => distinct_points q (hs _) (hs _) (hi.ne h)
  smoothMarks i := {
    U := X
    j := 𝟙 _
    sectionLift := s i
    factor := Category.comp_id _
    smooth := by rw [Category.id_comp]; exact SmoothOfRelativeDimension.smooth 1 q }

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Brody
