import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRealizableBox
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinLocalPair

/-! Affine neighborhoods around a section with uniform cutoffs at the limit marks. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Surface
namespace Realizable
open ComplexEtale WP.Geometry.Prestable

open Metric

attribute [local instance] PointedPrestableFamily.lfp
open ComplexEtale.Brody

theorem mark_box_except {g n : ℕ} {T : Scheme.{0}}
    (C : StableMarkedCurveFamily T g n) (q : T ⟶ Spec (CommRingCat.of ℂ)) [LocallyOfFiniteType q]
    (v : Point T) (t s : Fin n) (hne : t ≠ s) :
    ∃ (W : Scheme.{0}) (_ : IsAffine W) (r : W ⟶ C.prestable.curve) (_ : IsOpenImmersion r)
      (B : ℝ), (∀ w : Point W, (w ≫ r) (IsLocalRing.closedPoint ℂ) ∈
        C.prestable.projection.smoothLocus) ∧
      (∀ w : Point W, w ≫ r ≠ v ≫ C.prestable.marks s) ∧
      (v ≫ C.prestable.marks t) ∈ box (C.prestable.projection ≫ q) r B ∧
      ∀ s, (v ≫ C.prestable.marks s) ∈ box (C.prestable.projection ≫ q) r (B + 2) →
        (v ≫ C.prestable.marks s) ∈ box (C.prestable.projection ≫ q) r B := by
  let p := C.prestable.projection
  let _ := stableMarked_section_isClosedImmersion C s
  let V : C.prestable.curve.Opens :=
    ⟨(Set.range (C.prestable.marks s))ᶜ,
      (C.prestable.marks s).isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hm : (v ≫ C.prestable.marks t) (IsLocalRing.closedPoint ℂ) ∈ V :=
    fun h => Set.disjoint_left.mp (C.prestable.disjoint hne) (Set.mem_range_self _) h
  obtain ⟨U,hU,hu,h⟩ := exists_isAffineOpen_mem_and_subset
    (x := (v ≫ C.prestable.marks t) (IsLocalRing.closedPoint ℂ)) (U := p.smoothLocus ⊓ V)
    (show _ ∈ (p.smoothLocus ⊓ V : C.prestable.curve.Opens) from ⟨Sheet.mark_regular C t _,hm⟩)
  obtain ⟨w,hw⟩ := lift_affine_open (s := v ≫ C.prestable.marks t) hU hu
  let r := hU.fromSpec
  have he : ∀ᶠ B : ℝ in atTop, ∀ i, (∃ b, b ≫ r = v ≫ C.prestable.marks i) →
      (v ≫ C.prestable.marks i) ∈ box (p ≫ q) r B := by
    rw [eventually_all]
    intro i
    by_cases hi : ∃ b, b ≫ r = v ≫ C.prestable.marks i
    · obtain ⟨b,hb⟩ := hi
      have hb' : ∀ᶠ B : ℝ in atTop, bounded (r ≫ p ≫ q) B b :=
        (eventually_all_finset _).mpr fun s _ => eventually_gt_atTop _
      exact hb'.mono fun _ hB _ => ⟨b,hb,hB⟩
    exact Eventually.of_forall fun _ hn => (hi hn).elim
  obtain ⟨B,hB⟩ := he.exists
  refine ⟨_,inferInstance,r,inferInstance,B,?_,?_,hB t ⟨w,hw⟩,?_⟩
  · intro a
    refine (h ?_).1
    change r (a (IsLocalRing.closedPoint ℂ)) ∈ (U : Set C.prestable.curve)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  · intro a he'
    have hh : (a ≫ r) (IsLocalRing.closedPoint ℂ) ∈ U := by
      change r (a (IsLocalRing.closedPoint ℂ)) ∈ (U : Set C.prestable.curve)
      rw [← hU.range_fromSpec]
      exact Set.mem_range_self _
    apply (h hh).2
    rw [he']
    exact Set.mem_range_self _
  rintro i ⟨b,hb,_⟩
  exact hB i ⟨b,hb⟩

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
