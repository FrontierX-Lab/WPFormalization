import Papers.WP.Proof.AlgebraicGeometry.ActualClutchDropSystem
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexMarkedAtlasCoverage
import Papers.WP.Proof.AlgebraicGeometry.ActualReducedEtaleCharts

/-! Comparison between the old family of a contracted chart and a framed target chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

theorem reduced_piece (P : Pieces Y d) (i : Index Y) : IsReduced (P.family i).base := by
  let _ := (P i).coordinates.etale
  exact actualEtale_isReduced (P i).coordinates.projection

structure ComparisonChart (D : Family g n) (P : Pieces Y d) where
  target : Index Y
  W : Scheme.{0}
  affine : IsAffine W
  span : MarkedChartSpan D.ground (P.family target).ground D.family
    (P.family target).family W
  etale : Etale span.left

attribute [instance] ComparisonChart.affine ComparisonChart.etale

def ofIso (D : Family g n) (P : Pieces Y d) (i : Index Y)
    (u : Point D.base) (hu : u ≫ D.ground = 𝟙 _) {y : Model d}
    (hy : y ∈ (P i).coordinates.domain)
    (a : cartesianStableFamily D.family u ⟶ P.curve i y) :
    MarkedChartSpan D.ground (P.family i).ground D.family (P.family i).family k where
  curve := (cartesianStableFamily D.family u).prestable.curve
  projection := (cartesianStableFamily D.family u).prestable.projection
  left := u
  right := (P i).coordinates.point y
  comm := hu.trans ((P i).coordinates.ground_eq hy).symm
  toLeft := pullback.fst D.family.prestable.projection _
  toRight := a.iso.hom ≫ pullback.fst (P.family i).family.prestable.projection _
  leftCart := IsPullback.of_hasPullback _ _
  rightCart := (FreshMark.ofMarkedIso (F := (P.family i).family)
    (b := (P i).coordinates.point y) a).1
  marks := (cartesianStableFamily D.family u).prestable.marks
  section_eq := (cartesianStableFamily D.family u).prestable.section_eq
  leftMarks := cartesianMarks_fst _ _ _ D.family.prestable.section_eq
  rightMarks := (FreshMark.ofMarkedIso (F := (P.family i).family)
    (b := (P i).coordinates.point y) a).2

theorem compare_at (hr : 2 < 2 * g + n) (D : Family g n) [IsAffine D.base] (P : Pieces Y d)
    (hY : chartAtlas Y) (u : Point D.base) (hu : u ≫ D.ground = 𝟙 _) :
    ∃ (A : ComparisonChart D P) (w : Point A.W) (y : Model d),
      y ∈ (P A.target).coordinates.domain ∧ w ≫ A.span.left = u ∧
      w ≫ A.span.right = (P A.target).coordinates.point y := by
  obtain ⟨j,y,hy,⟨a⟩⟩ := P.covers hY (cartesianStableFamily D.family u)
  let s := D.ground
  let t := (P.family j).ground
  obtain ⟨Q, ⟨b⟩, _, hfin, _, _⟩ := exists_actualStableFiniteDiagonal
    (cartesianStableFamily D.family (pullback.fst s t))
    (cartesianStableFamily (P.family j).family (pullback.snd s t))
    (pullback.fst s t ≫ s) hr
  let C : MarkedChartSpan s t D.family (P.family j).family Q.left :=
    MarkedChartSpan.represented b
  have hc : C.Universal := MarkedChartSpan.represented_universal b
  obtain ⟨w,hw,_⟩ := hc (ofIso D P j u hu hy a)
  exact ⟨⟨j,Q.left,isAffine_of_isAffineHom Q.hom,C,P.etale hY D j C hc⟩,
    w,y,hy,hw.1,hw.2.1⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget
