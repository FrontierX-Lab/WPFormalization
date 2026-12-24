import Papers.WP.Proof.AlgebraicGeometry.ActualComplexUltrafilterSpecialization
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealFiniteAtlas

/-! Realizing a comparison over the generic point by actual complex isomorphisms. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra

local notation:max "pt " R:max => Spec (CommRingCat.of R)
variable {R S : Type} [CommRing R] [CommRing S] {W X : Scheme.{0}}

variable {I : Type} (l : Ultrafilter I) (p : W ⟶ pt ℂ)

local notation "V" => (finite l : Type)
local notation "F" => FieldOf l

open WP.Geometry.Prestable
variable {g n : ℕ} {q : X ⟶ pt ℂ}
    {G : StableMarkedCurveFamily W g n} {H : StableMarkedCurveFamily X g n}


variable {p}

def link {T : Scheme.{0}} {x : T ⟶ W} {y : T ⟶ X}
    (h : x ≫ p = y ≫ q) (a : cartesianStableFamily G x ⟶ cartesianStableFamily H y) :
    MarkedChartSpan p q G H T where
  curve := (cartesianStableFamily G x).prestable.curve
  projection := (cartesianStableFamily G x).prestable.projection
  left := x
  right := y
  comm := h
  toLeft := pullback.fst G.prestable.projection _
  toRight := a.iso.hom ≫ pullback.fst H.prestable.projection _
  leftCart := IsPullback.of_hasPullback _ _
  rightCart := (FreshMark.ofMarkedIso («F» := H) (b := y) a).1
  marks := (cartesianStableFamily G x).prestable.marks
  section_eq := (cartesianStableFamily G x).prestable.section_eq
  leftMarks := cartesianMarks_fst _ _ _ G.prestable.section_eq
  rightMarks := (FreshMark.ofMarkedIso («F» := H) (b := y) a).2

variable [IsAffine W] [IsAffine X] [LocallyOfFiniteType p] [LocallyOfFiniteType q]

theorem represent_arrow (hr : 2 < 2 * g + n) (x : pt F ⟶ W) (y : pt F ⟶ X)
    (hx : x ≫ p = Spec.algebraMap ℂ F) (hy : y ≫ q = Spec.algebraMap ℂ F)
    (a : cartesianStableFamily G x ⟶ cartesianStableFamily H y) :
    ∃ (b : I → Rational p) (c : I → Rational q),
      sample l (fun i => (b i).val) = read x ∧ sample l (fun i => (c i).val) = read y ∧
      ∀ i, Nonempty (cartesianStableFamily G (b i).val ⟶ cartesianStableFamily H (c i).val) := by
  obtain ⟨Q, ⟨e⟩, _, _, _, _⟩ := exists_actualStableChartPullback p q G H hr
  let C := MarkedChartSpan.represented e
  let L := link (hx.trans hy.symm) a
  obtain ⟨v,hv,_⟩ := MarkedChartSpan.represented_universal e L
  have hv₁ : v ≫ C.left = x := hv.1
  have hv₂ : v ≫ C.right = y := hv.2.1
  let _ : IsAffine Q.left := isAffine_of_isAffineHom Q.hom
  let _ : LocallyOfFiniteType C.left :=
    inferInstanceAs (LocallyOfFiniteType (Q.hom ≫ pullback.fst p q))
  have he : v ≫ C.left ≫ p = Spec.algebraMap ℂ F := by rw [← Category.assoc, hv₁, hx]
  obtain ⟨w, hw⟩ := represent l (C.left ≫ p) v he
  refine ⟨fun i => ⟨(w i).val ≫ C.left, (Category.assoc _ _ _).trans (w i).property⟩,
    fun i => ⟨(w i).val ≫ C.right, by rw [Category.assoc, ← C.comm]; exact (w i).property⟩,
    ?_, ?_, fun i => ⟨(C.reindex (w i).val).onCartesianFamilies⟩⟩
  · change sample l (fun i => (w i).val ≫ C.left) = _
    rw [sample_comp, hw, ← read_comp, hv₁]
  · change sample l (fun i => (w i).val ≫ C.right) = _
    rw [sample_comp, hw, ← read_comp, hv₂]


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Ultra
