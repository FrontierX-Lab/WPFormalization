import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalOrbitPositive

/-! Detect all exterior labels and characterize a vanishing return term by the actual census. -/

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

open MulAction OrderTrace
variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)


theorem destinationFibre_pos (j : {j : Fin S.n // j ≠ i}) :
    0 < destinationFibre hS hd i σ j := by
  obtain ⟨v,hv⟩ := targetLabel_surjective hS hd i σ j
  exact lt_of_lt_of_le (destinationMass_pos hS hd i σ v)
    (ENNReal.le_tsum (f := fun b : {v // targetLabel hS hd i σ v = j} =>
      destinationMass hS hd i σ b.val) ⟨v,hv⟩)

theorem destinationFibre_finite (j : {j : Fin S.n // j ≠ i}) :
    destinationFibre hS hd i σ j ≠ ⊤ := by
  have hf := actualWPModuliMeasure_finite S.g S.n S.L S.hs S.hp
  rw [actualWP_grouped hS hd i σ] at hf
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mp hf).1 (ENNReal.le_tsum j)

theorem interiorMass_zero_iff :
    interiorMass hS hd i σ = 0 ↔ IsEmpty (census hS hd i σ).Bend := by
  rw [interiorMass,mul_eq_zero,or_iff_right (by norm_num),ENNReal.tsum_eq_zero]
  constructor
  · intro h
    constructor
    intro b
    let w := (census hS hd i σ).bendCode b
    let v : returnOrbits hS hd i σ := ⟨orbit S.G w,w,⟨b,rfl⟩,rfl⟩
    exact (returnMass_pos hS hd i σ v).ne' (h v)
  intro h v
  exact h.false (seedWord_mem v).choose |>.elim

theorem actualWP_one_boundary (hn : S.n = 1) :
    actualWPModuliMeasure S.g S.n S.L Set.univ = interiorMass hS hd i σ := by
  have he : IsEmpty {j : Fin S.n // j ≠ i} :=
    ⟨fun j => j.property (Fin.ext (show j.val.val = i.val by omega))⟩
  rw [actualWP_grouped hS hd i σ,tsum_empty,zero_add]

theorem one_boundary_bend (hn : S.n = 1) : Nonempty (census hS hd i σ).Bend := by
  apply not_isEmpty_iff.mp
  intro h
  have hp := actualWP_mass_pos S
  rw [actualWP_one_boundary hS hd i σ hn,(interiorMass_zero_iff hS hd i σ).mpr h,
    ENNReal.toReal_zero] at hp
  exact lt_irrefl _ hp


end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
