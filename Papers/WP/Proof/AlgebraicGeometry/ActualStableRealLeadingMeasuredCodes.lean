import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingFibreAction

/-! Measurable length coordinates on the original quotient for actual based words. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading

open WP.External MeasureTheory WP.V5.GenuineChildCut Filter
open scoped _root_.Topology
variable {g n : ℕ}
open Real
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.WPSource
open WP.V5.BoundaryRelabelProposal
open scoped ENNReal
open Function Set

open WP.Geometry.HyperbolicGaps.Normal WP.V5.Stage1.CoherentLift
namespace Fixed
open WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements






open scoped UpperHalfPlane
variable {S : Fixed}

theorem read_measurable (p : S.Words) : Measurable (fun y : S.X => readWords (S := S) y p) := by
  let proj' : S.Reps → S.X := BorderedWP.toMarkedClass
  have hproj' : Topology.IsQuotientMap proj' := isQuotientMap_quot_mk
  have hh (b : Deck (actualWPReference S.g S.n S.hs).val) (x : ℝ) :
      IsOpen {ρ : S.Reps | physicalLength (ρ.val.hom b) < x} := by
    have he : {ρ : S.Reps | physicalLength (ρ.val.hom b) < x} =
        ⋃ z : ℍ, {ρ : S.Reps | dist z ((ρ.val.hom b) • z) < x} := by
      ext ρ
      let d := ρ.val.hom b
      have hBelow : BddBelow (range (fun z : ℍ => dist z (d • z))) :=
        ⟨0, fun y ⟨z,hz⟩ => hz ▸ dist_nonneg⟩
      change physicalLength d < x ↔ _
      rw [physicalLength,csInf_lt_iff hBelow ⟨_,mem_range_self UpperHalfPlane.I⟩]
      simp only [mem_iUnion,mem_ofPred_eq]
      exact ⟨by rintro ⟨_,⟨z,rfl⟩,hz⟩; exact ⟨z,hz⟩,
        fun ⟨z,hz⟩ => ⟨_,mem_range_self z,hz⟩⟩
    have h : Continuous (fun ρ : Representation (actualWPReference S.g S.n S.hs) => ρ.hom b) :=
      (continuous_apply b).comp continuous_induced_dom
    rw [he]
    exact isOpen_iUnion fun _ => isOpen_lt (continuous_const.dist
      ((h.comp continuous_subtype_val).smul continuous_const)) continuous_const
  induction p using Quotient.inductionOn with
  | _ p =>
    apply Measurable.prodMk
    · apply measurable_of_Iio
      intro x
      apply IsOpen.measurableSet
      apply hproj'.isOpen_preimage.mp
      exact hh p.2 x
    apply measurable_of_Iio
    intro x
    apply IsOpen.measurableSet
    apply hproj'.isOpen_preimage.mp
    exact hh (p.2 * p.1) x

theorem read_fixed (p : S.Words) (u : MulAction.stabilizer S.G p) (y : S.X) :
    readWords (S := S) (u • y) p = readWords (S := S) y p := by
  have hh := readWords_move (S := S) y u.val⁻¹ p
  rw [inv_inv,show u.val⁻¹ • p = p from MulAction.mem_stabilizer_iff.mp
    ((MulAction.stabilizer S.G p).inv_mem u.property)] at hh
  exact hh

end Fixed
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading
