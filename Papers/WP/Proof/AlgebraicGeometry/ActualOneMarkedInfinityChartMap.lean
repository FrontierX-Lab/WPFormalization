import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealOneMarkedFrame
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassZChartRescaleReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualOnePointWeierstrassProjectiveBaseChangeAffine

/-! The scalar and variable changes on the marked projective cubic have the
same description on the affine chart Y = 1. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.AlgebraicGeometry.CurveGenus

open WP.Geometry.Cohomology

open WP.Geometry.SectionConormal WP.Geometry.IntrinsicConormalMatching.Coherence

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked

open WeierstrassProjective
open scoped WP.AlgebraicGeometry.MarkedCurves.WeierstrassProjective
local notation "X₁" => Spec (CommRingCat.of (Polynomial ℂ))
open WP.Geometry.GlobalConormal WP.Geometry.SectionConormal.Comparison
open scoped TensorProduct
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open HomogeneousLocalization

variable {R S : Type} [CommRing R] [CommRing S] {A B : R} {C D : S}

def Reads (v : projectiveCurve S C D ⟶ projectiveCurve R A B) (u : S) : Prop :=
  ∃ f : normalizedChartRing R A B 1 →+* normalizedChartRing S C D 1,
    Spec.map (CommRingCat.ofHom f) ≫ infinityOpen R A B = infinityOpen S C D ≫ v ∧
    f (normalizedChartVariable R A B 1 0) =
      algebraMap S (normalizedChartRing S C D 1) u * normalizedChartVariable S C D 1 0

theorem reads_chart (v : projectiveCurve S C D ⟶ projectiveCurve R A B) (u : S)
    (r : chartRing R A B 1 →+* chartRing S C D 1)
    (he : Spec.map (CommRingCat.ofHom r) ≫ intoCurve R A B 1 = intoCurve S C D 1 ≫ v)
    (hx : r (chartCoordinate R A B 1 0) =
      chartGround S C D 1 u * chartCoordinate S C D 1 0) : Reads v u := by
  let e := normalizedChartEquiv R A B 1
  let E := normalizedChartEquiv S C D 1
  refine ⟨E.toRingHom.comp (r.comp e.symm.toRingHom), ?_, ?_⟩
  · unfold infinityOpen
    rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp,
      Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
      ← Category.assoc (Spec.map (CommRingCat.ofHom e.symm.toRingHom)), ← Spec.map_comp]
    have hh : CommRingCat.ofHom e.toRingHom ≫ CommRingCat.ofHom e.symm.toRingHom =
        𝟙 (CommRingCat.of (chartRing R A B 1)) :=
      CommRingCat.hom_ext (RingHom.ext e.symm_apply_apply)
    rw [hh, Spec.map_id, Category.id_comp, he, Category.assoc]
  · change E (r (e.symm _)) = _
    rw [normalizedChartEquiv_symm_variable, hx, map_mul, normalizedChartEquiv_ground]
    rw [← normalizedChartEquiv_symm_variable S C D 1 0, E.apply_symm_apply]

set_option maxHeartbeats 1100000 in
-- Transport both degree-one fractions through the chosen graded map.
theorem reads_graded (F : grading R A B →+*ᵍ grading S C D)
    (hf : HomogeneousIdeal.irrelevant (grading S C D) ≤
      (HomogeneousIdeal.irrelevant (grading R A B)).map F)
    (u : S) (hy : F (variableClass R A B 1) = variableClass S C D 1)
    (hx : F (variableClass R A B 0) =
      algebraMap S (CoordinateRing S C D) u * variableClass S C D 0) :
    Reads (A := A) (B := B) (C := C) (D := D) (Proj.map F hf) u := by
  have ex (z : CoordinateRing S C D) (h : F (variableClass R A B 1) = z)
      (hz : z ∈ grading S C D 1) :
      ∃ r : chartRing R A B 1 →+* Away (grading S C D) z,
        Spec.map (CommRingCat.ofHom r) ≫ intoCurve R A B 1 =
        Proj.awayι (grading S C D) z hz Nat.zero_lt_one ≫ Proj.map F hf := by
    subst z
    exact ⟨Away.map F _, (Proj.awayι_comp_map F hf Nat.zero_lt_one _
      (variableClass_degree_one R A B 1)).symm⟩
  obtain ⟨r, hr⟩ := ex _ hy (variableClass_degree_one S C D 1)
  refine reads_chart _ _ r hr ?_
  let i := algebraMap S (grading S C D 0)
  exact gradedChart_pullback_fraction F hf
    (variableClass_degree_one R A B 1) (variableClass_degree_one R A B 0)
    (variableClass_degree_one S C D 1) (variableClass_degree_one S C D 0)
    1 (i u) (i u) isUnit_one (hy.trans (mul_one _).symm) hx (mul_one _) r hr

end WP.AlgebraicGeometry.MarkedCurves.StableReal.OneMarked
