import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasArrows
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The analytic pieces cover every complex stable curve. Two parameters
are related by a comparison arrow exactly when the actual marked curves
are isomorphic. Each prescribed marked isomorphism determines its own
unique complex point on the comparison scheme. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}

variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable (P) (R : P.Pairs)

abbrev curve (i : Index Y) (x : Model d) :=
  cartesianStableFamily (P.family i).family ((P i).coordinates.point x)

theorem covers (hY : StableMarkedFamilyOver.chartAtlas Y)
    (D : StableMarkedCurveFamily ground g n) :
    ∃ (i : Index Y) (x : Model d), x ∈ (P i).coordinates.domain ∧
      Nonempty (D ⟶ P.curve i x) := by
  let X : Family g n := ⟨ground, inferInstance, 𝟙 _, D⟩
  obtain ⟨W, C, _, he, hc⟩ := hY X
  obtain ⟨i, z, hz⟩ := hc default
  let _ := he i
  obtain ⟨w, hw, _⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    (C i).left (𝟙 ground) z hz
  let s := w ≫ (C i).right
  have hs : s ≫ (Y i).ground = 𝟙 _ := by
    rw [show s = _ from rfl, Category.assoc, ← (C i).comm, ← Category.assoc, hw]
    exact Category.id_comp _
  let j : Index Y := ⟨i, s, hs⟩
  let v := (P j).coordinates.point (P j).x
  have hv : v ≫ (P j).j = s := (P j).center
  have a : cartesianStableFamily D (w ≫ (C i).left) ⟶
      cartesianStableFamily (Y i).family s := ((C i).reindex w).onCartesianFamilies
  rw [hw, ← hv] at a
  exact ⟨j, (P j).x, (P j).mem, ⟨(cartesianStableFamilyIdentity.app D).inv ≫ a ≫
    ((cartesianStableFamilyComposition (P j).j v).app (Y i).family).inv⟩⟩

def comparisonOfIso {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) : P.Span i j ground where
  curve := (P.curve i x).prestable.curve
  projection := (P.curve i x).prestable.projection
  left := (P i).coordinates.point x
  right := (P j).coordinates.point y
  comm := ((P i).coordinates.ground_eq hx).trans ((P j).coordinates.ground_eq hy).symm
  toLeft := pullback.fst (P.family i).family.prestable.projection _
  toRight := a.iso.hom ≫ pullback.fst (P.family j).family.prestable.projection _
  leftCart := IsPullback.of_hasPullback _ _
  rightCart := (FreshMark.ofMarkedIso (F := (P.family j).family)
    (b := (P j).coordinates.point y) a).1
  marks := (P.curve i x).prestable.marks
  section_eq := (P.curve i x).prestable.section_eq
  leftMarks := cartesianMarks_fst _ _ _ (P.family i).family.prestable.section_eq
  rightMarks := (FreshMark.ofMarkedIso (F := (P.family j).family)
    (b := (P j).coordinates.point y) a).2

variable {P}

theorem realizes_iso {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain)
    (a : P.curve i x ⟶ P.curve j y) :
    ∃! w : Point (R i j).W, (P.comparisonOfIso hx hy a).Factors (R i j).span w :=
  (R i j).universal _

theorem overlap_iff {i j : Index Y} {x y : Model d}
    (hx : x ∈ (P i).coordinates.domain) (hy : y ∈ (P j).coordinates.domain) :
    Nonempty (P.curve i x ⟶ P.curve j y) ↔
      ∃ a : Arrow R, a.i = i ∧ a.j = j ∧
        x ∈ (diagram R).overlap a ∧ (diagram R).arrow a x = y := by
  constructor
  · rintro ⟨e⟩
    obtain ⟨w, hw, _⟩ := realizes_iso R hx hy e
    let a : Arrow R := ⟨i, j, x, y, w, hx, hy, hw.1, hw.2.1⟩
    exact ⟨a, rfl, rfl, a.branch.center, a.branch.maps_center⟩
  · rintro ⟨a, rfl, rfl, hz, rfl⟩
    have h := ((R a.i a.j).span.reindex (a.branch.point x)).onCartesianFamilies
    change cartesianStableFamily _ (a.branch.point x ≫ (R a.i a.j).span.left) ⟶
      cartesianStableFamily _ (a.branch.point x ≫ (R a.i a.j).span.right) at h
    rw [a.branch.left x hz, a.branch.right x hz] at h
    exact ⟨h⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
