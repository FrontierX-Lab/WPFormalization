import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutShortAxis

/-! A finite word window along a varying reference cuff. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource


namespace Surface

open WP.V5.Local.BorderedWP
open Physical.Holonomy.Goldman.Periods
open scoped UpperHalfPlane Manifold MatrixGroups
open WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.Geometry.HyperbolicModel
open Physical.Holonomy.Goldman.Periods.Filling
open WP.Geometry.Prestable Pieces
namespace Realizable

open Metric

open IsManifold Developing
open WP.V5.Local.ConformalWitness.CuspPuncturedDisk
open WP.V5.Local.WeilPetersson WP.Geometry.HyperbolicBoundary
open scoped Real
local notation "πi" => (Complex.ofReal Real.pi * Complex.I)
local notation "tw" => (2 * Complex.ofReal Real.pi * Complex.I)
local notation "SL₂" => SL(2, ℝ)

open Leading.Fixed.Trinion.Walk
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicThin Axial Axial.Classification
variable {n : ℕ} {R₀ : CofiniteSurfaceGroup} {P : PeripheralSystem R₀.val n}
  (ρ : BorderedWP.MarkedRepresentation P 0)
local notation "D₀" => Deck (Subtype.val R₀)
local notation "Y" => BorderedWP.markedImage ρ
local notation "M" => markedReferenceDeckEquiv ρ
local notation "Γ" => linearGroup (Y)


open WP.Geometry.HyperbolicMargulis Axial.PrimitiveRoots FreeLoops

open WP.V5.BoundaryRelabelProposal WP.V5.Stage1.MarkedPantsFamilyProposal
open BorderedWP.TraceCoordinates WP.V5.Local.MarkedReference
open WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
variable {g : ℕ}
local notation "X₀" => BorderedWP.MarkedRepresentation P 0


private theorem move_conjugate (f d : PSL2) (z : ℍ) {R : ℝ}
    (hf : dist UpperHalfPlane.I (f • z) ≤ R) (hd : dist z (d • z) < 1 / 2) :
    dist ((f * d * f⁻¹) • UpperHalfPlane.I) UpperHalfPlane.I ≤ 2 * R + 1 / 2 := by
  let g := f * d * f⁻¹
  have h : dist (g • (f • z)) (f • z) < 1 / 2 := by
    rw [dist_comm, show g • (f • z) = f • (d • z) by
      simp only [g, mul_smul, inv_smul_smul], (isometry_smul ℍ f).dist_eq]
    exact hd
  have hb := dist_triangle (g • UpperHalfPlane.I) (g • (f • z)) (f • z)
  rw [(isometry_smul ℍ g).dist_eq] at hb
  have hc := dist_triangle (g • UpperHalfPlane.I) (f • z) UpperHalfPlane.I
  rw [dist_comm (f • z) UpperHalfPlane.I] at hc
  change dist (g • UpperHalfPlane.I) _ ≤ _
  linarith

theorem finite_near_cuff (c : D₀) (hc : IsAxial (ρ.val.hom c)) :
    ∃ S : Set (D₀), S.Finite ∧ ∀ᶠ σ in 𝓝 ρ, ∀ d : D₀,
      ∀ z ∈ axisSet (σ.val.hom c), dist z (σ.val.hom d • z) < 1 / 2 →
        ∃ b : D₀, b * d * b⁻¹ ∈ S := by
  have he : Continuous (fun σ : X₀ => σ.val.hom c) :=
    (continuous_representation_evaluation R₀ c).comp continuous_subtype_val
  obtain ⟨R,hR⟩ := compact_near_axis (he.continuousAt (x := ρ)) hc
  let K : Set PSL2 := (fun g : PSL2 => g • UpperHalfPlane.I) ⁻¹'
    closedBall UpperHalfPlane.I (2 * R + 1 / 2)
  have hK : IsCompact K := WP.V5.RootedHolonomy.isProperMap_psl_smul_I.isCompact_preimage
    (isCompact_closedBall _ _)
  obtain ⟨W,hW,hs⟩ := actual_fricke_locally_finite_compact_words_of_geometric_limit ρ K hK
    (fun F _ hF => fricke_geometric_limit_eq_actual_range F id ρ hF)
  refine ⟨_,hs,?_⟩
  filter_upwards [hW,hR] with σ hw hσ
  intro d z hz hd
  obtain ⟨k,hk⟩ := hσ z hz
  refine ⟨c ^ k,σ,hw,?_⟩
  rw [map_mul,map_mul,map_inv,map_zpow]
  exact move_conjugate _ _ _ hk hd

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
