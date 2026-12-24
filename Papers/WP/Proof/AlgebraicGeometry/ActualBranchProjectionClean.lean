import Papers.WP.Proof.AlgebraicGeometry.ActualBranchProjectionTranslation

/-! The smooth window retains only the zero branch value. Nodal windows miss all branch values. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.IntegralCover


open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry.NodeAlgebra
open NodeLaurent Polynomial IsLocalRing
open SepTree SepTree.AxisChart
open scoped WP.AlgebraicGeometry.UniversalSmoothing.BaseChange

variable {R : Type} [CommRing R] [IsLocalRing R] {g n : ℕ}

local notation "k" => ResidueField R
local notation "ι" => Spec.map (CommRingCat.ofHom (residue R))
local notation "V" => Spec (CommRingCat.of R)

abbrev lineCoordinate (R : Type) [CommRing R] : R[X] →ₐ[R] R[X] := AlgHom.id R _

theorem clean_line (F : PointedPrestableFamily (V) g n) {x : F.curve}
    (hx : F.projection x = closedPoint R) (W : Window F.projection x R[X])
    (v : Spec (CommRingCat.of (k)) ⟶ F.curve) (hv : v ≫ F.projection = (ι))
    (hv' : v (closedPoint (k)) = x) :
    ∃ U : Window F.projection x R[X], X ∈ U.centre.asIdeal ∧
      ∀ i (z : U.src), U.inc z ∈ Set.range (F.marks i) → X ∈ (U.coord z).asIdeal := by
  obtain ⟨Y, _, hY⟩ := W.avoid_other F
  by_cases h : ∃ i, x ∈ Set.range (F.marks i)
  · obtain ⟨i, hi⟩ := h
    have he : F.marks i ≫ F.projection = Spec.map (CommRingCat.ofHom (RingHom.id R)) := by
      rw [F.section_eq]
      exact (Spec.map_id _).symm
    obtain ⟨U, hu, ht, hs⟩ := Y.translate (RingHom.id R) Function.surjective_id (F.marks i)
      he (section_at_centre hx _ (F.section_eq i) hi)
    refine ⟨U, ht, ?_⟩
    intro j z hz
    by_cases he : i = j
    · exact hs z (he.symm ▸ hz)
    have hh : x ∉ Set.range (F.marks j) := Set.disjoint_left.mp (F.disjoint he) hi
    exact False.elim (Set.disjoint_left.mp (hY j hh) (hu ▸ Set.mem_range_self z) hz)
  · obtain ⟨U, hu, ht, _⟩ := Y.translate (residue R) residue_surjective v hv hv'
    refine ⟨U, ht, ?_⟩
    intro i z hz
    have hh : x ∉ Set.range (F.marks i) := fun h' => h ⟨i, h'⟩
    exact False.elim (Set.disjoint_left.mp (hY i hh) (hu ▸ Set.mem_range_self z) hz)

theorem line_disc (F : PointedPrestableFamily (V) g n) {x : F.curve}
    (hx : F.projection x = closedPoint R) (W : Window F.projection x R[X])
    (v : Spec (CommRingCat.of (k)) ⟶ F.curve) (hv : v ≫ F.projection = (ι))
    (hv' : v (closedPoint (k)) = x) :
    ∃ D : Disc F.projection x (lineCoordinate R),
      ∀ i z, D.inc z ∈ Set.range (F.marks i) →
        algebraMap R[X] (Localization.Away D.s) X ∈ z.asIdeal := by
  obtain ⟨U, ht, hu⟩ := clean_line F hx W v hv hv'
  obtain ⟨D, u, hu₁, hu₂, _⟩ := U.disc (lineCoordinate R)
    (RingHom.isIntegral_of_surjective _ Function.surjective_id) hx ht (fun _ he => he)
  refine ⟨D, fun i z hz => ?_⟩
  have h := hu i (u z) (by rw [← Scheme.Hom.comp_apply, hu₂]; exact hz)
  rw [← Scheme.Hom.comp_apply, hu₁] at h
  exact h

theorem node_disc (E : StableMarkedCurveFamily (V) g n)
    {x : E.prestable.curve} (h : E.prestable.projection x = closedPoint R)
    {d : R} (W : Window E.prestable.projection x (NodeRing R d))
    (hx : nodeX d ∈ W.centre.asIdeal) (hy : nodeY d ∈ W.centre.asIdeal) :
    ∃ D : Disc E.prestable.projection x (quadraticCoordinate d),
      (∀ i, Disjoint (Set.range D.inc) (Set.range (E.prestable.marks i))) ∧
      nodeX d ∈ (Spec.algebraMap _ _ D.point).asIdeal ∧
      nodeY d ∈ (Spec.algebraMap _ _ D.point).asIdeal := by
  obtain ⟨U, he, hu⟩ := W.avoid_other E.prestable
  have hx' : nodeX d ∈ U.centre.asIdeal := he.symm ▸ hx
  have hy' : nodeY d ∈ U.centre.asIdeal := he.symm ▸ hy
  let f := quadraticCoordinate d
  have hf : f X = nodeX d + nodeY d := aeval_X _
  have hi : f.toRingHom.IsIntegral := by
    let _ := f.toRingHom.toAlgebra
    let _ : Module R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toModule
    let _ : SMul R[X] (NodeRing R d) := f.toRingHom.toAlgebra.toSMul
    have : IsScalarTower R R[X] (NodeRing R d) :=
      IsScalarTower.of_algebraMap_eq (fun a => (f.commutes a).symm)
    have : Module.Finite R[X] (NodeRing R d) := node_finite d R[X] X hf
    exact fun z => _root_.IsIntegral.of_finite R[X] z
  have ht : f X ∈ U.centre.asIdeal := hf.symm ▸ U.centre.asIdeal.add_mem hx' hy'
  obtain ⟨D, u, hu₁, hu₂, h₀⟩ := U.disc f hi h ht fun q hq =>
    PrimeSpectrum.ext (quadratic_unique d _ _ hx' hy' (congrArg PrimeSpectrum.asIdeal hq))
  have hz : Spec.algebraMap (NodeRing R d) _ D.point = U.centre := by
    rw [← hu₁, Scheme.Hom.comp_apply, h₀]
  refine ⟨D, ?_, hz.symm ▸ hx', hz.symm ▸ hy'⟩
  intro i
  rw [← hu₂]
  exact (hu i (W.node_no_mark E h hx hy i)).mono_left (by
    rintro _ ⟨y, rfl⟩
    exact ⟨u y, rfl⟩)

end WP.AlgebraicGeometry.MarkedCurves.IntegralCover
