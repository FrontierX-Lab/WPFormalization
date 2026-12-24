import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointPhysicalOrbitMass

/-! Recover the physical WP mass from marked integrals on all actual gap stabilizers. -/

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

variable (hS : ∀ j, 0 < S.L j) (hd : 0 < pantsDimension S.g S.n)
    (i : Fin S.n) (σ : S.Reps)

def gapOrbitMass : ℝ≥0∞ :=
  physicalOrbitMass (trueExits hS hd i σ) (exteriorGapWeight (S.L i)) +
    (2 : ℝ≥0∞)⁻¹ * physicalOrbitMass (trueReturns hS hd i σ) (inside (S.L i))

theorem gapOrbitMass_eq :
    gapOrbitMass hS hd i σ =
      ENNReal.ofReal (S.L i) * actualWPModuliMeasure S.g S.n S.L Set.univ := by
  have he := exteriorGap_measurable (S.L i)
  have hb := measurable_inside (S.L i)
  have hm : Measurable (fun q => physicalWordSum (trueExits hS hd i σ)
      (exteriorGapWeight (S.L i)) (S.section_exists.choose q)) :=
      (physicalWordSum_measurable (trueExits hS hd i σ) he).comp
    S.section_exists.choose_spec.1
  have ht : Measurable (fun q => physicalWordSum (trueReturns hS hd i σ)
      (inside (S.L i)) (S.section_exists.choose q)) :=
      (physicalWordSum_measurable (trueReturns hS hd i σ) hb).comp
    S.section_exists.choose_spec.1
  rw [gapOrbitMass,← S.measure_volume,
    ← physicalOrbitMass_eq _ (fun v => edge_orbit hS hd i σ v) he,
    ← physicalOrbitMass_eq _ (fun v => bend_orbit hS hd i σ v) hb,
    ← lintegral_const_mul _ ht,← lintegral_add_left hm]
  simp_rw [physical_census hS hd i σ,lintegral_const]

theorem true_mass_from_orbits :
    (actualWPModuliMeasure S.g S.n S.L Set.univ).toReal =
      (gapOrbitMass hS hd i σ).toReal / S.L i := by
  rw [gapOrbitMass_eq,ENNReal.toReal_mul,ENNReal.toReal_ofReal (hS i).le]
  field_simp [(hS i).ne']

theorem gapOrbitMass_finite :
    gapOrbitMass hS hd i σ ≠ ⊤ := by
  rw [gapOrbitMass_eq]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (actualWPModuliMeasure_finite S.g S.n S.L S.hs S.hp)

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
