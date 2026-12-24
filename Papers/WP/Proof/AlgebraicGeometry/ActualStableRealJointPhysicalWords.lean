import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingCodeOrbits
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFourOrbit

/-! Borel evaluation of both physical lengths attached to a pair of deck words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale Pieces WP.External WP.V5.GenuineChildCut MeasureTheory


open Leading Leading.Fixed WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.Joint
open WP.Geometry.HyperbolicGaps.Normal
open scoped ENNReal UpperHalfPlane MatrixGroups
variable {S : Fixed}

theorem word_length_measurable (d : Deck S.Source.val) (f : S.X → ℝ)
    (h : ∀ ρ : S.Reps, f (BorderedWP.toMarkedClass ρ) = physicalLength (ρ.val.hom d)) :
    Measurable f := by
  have he : Continuous (fun ρ : S.Reps => ρ.val.hom d) := by
    have hh : Continuous (fun τ : FN.Representation S.Source => τ.hom d) :=
      (continuous_apply d).comp continuous_induced_dom
    exact hh.comp continuous_subtype_val
  apply measurable_of_Iio
  intro t
  apply IsOpen.measurableSet
  change IsOpen ((fun ρ : S.Reps => f (BorderedWP.toMarkedClass ρ)) ⁻¹' Set.Iio t)
  have ha : (fun ρ : S.Reps => f (BorderedWP.toMarkedClass ρ)) ⁻¹' Set.Iio t =
      ⋃ z : ℍ, {ρ : S.Reps | dist z (ρ.val.hom d • z) < t} := by
    ext ρ
    change f (BorderedWP.toMarkedClass ρ) < t ↔ _
    have hb : BddBelow (Set.range (fun z : ℍ => dist z (ρ.val.hom d • z))) :=
      ⟨0,fun _ ⟨_,hz⟩ => hz ▸ dist_nonneg⟩
    rw [h,physicalLength,csInf_lt_iff hb ⟨_,Set.mem_range_self UpperHalfPlane.I⟩]
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_,⟨z,rfl⟩,hz⟩
      exact ⟨z,hz⟩
    rintro ⟨z,hz⟩
    exact ⟨_,Set.mem_range_self z,hz⟩
  rw [ha]
  exact isOpen_iUnion fun z =>
    isOpen_lt (continuous_const.dist (he.smul continuous_const)) continuous_const

theorem word_pair_measurable (w : S.Words) : Measurable (fun x : S.X => readWords x w) := by
  induction w using Quotient.inductionOn with
  | _ p =>
    exact (word_length_measurable (S := S) p.2 (fun x => (readWords x (BasedPair.label p.1 p.2)).1)
      (fun _ => rfl)).prodMk (word_length_measurable (S := S) (p.2 * p.1)
        (fun x => (readWords x (BasedPair.label p.1 p.2)).2) (fun _ => rfl))

theorem countable_words (S : Fixed) : Countable S.Words := by
  let _ : Countable (Deck S.Source.val) := inferInstance
  exact Quotient.mk_surjective.countable

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
