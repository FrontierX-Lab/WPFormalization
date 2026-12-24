import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideOrbit
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutWeakRise

/-! Locally finite products of short-geodesic cutoff factors. -/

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


open WP.V5.Local.CoreMarking WP.V5.Local.ConformalWitness.ScreenedFiniteCap
namespace Outside

local notation "C₀" => BorderedWP.MarkedClass P 0
local notation "U₀" => BorderedWP.Moduli P 0
variable {i j : Fin n}


open Physical.Weak

theorem nearby (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀) :
    ∃ T : Finset (curves P i j), ∀ᶠ y in 𝓝 x, ∀ w : curves P i j,
      distance y w.val < 1 / 2 → w ∈ T := by
  obtain ⟨σ,hσ⟩ := Quot.exists_rep x
  change toMarkedClass σ = x at hσ
  obtain ⟨S,hS,hs⟩ := short_words σ D
  have hfinite := (hS.image (project (R₀ := R₀))).preimage
    (Subtype.val_injective (p := fun w => w ∈ curves P i j)).injOn
  refine ⟨hfinite.toFinset,?_⟩
  rw [← hσ]
  apply Filter.mem_of_superset (isOpenMap_toMarkedClass.image_mem_nhds hs)
  rintro _ ⟨τ,hτ,rfl⟩ w hw
  obtain ⟨d,hd,hp,_,he⟩ := w.property
  rw [← he,distance_rep] at hw
  obtain ⟨b,hb⟩ := hτ d hd hp hw
  rw [Set.Finite.mem_toFinset]
  exact ⟨_,hb,(show project (b * d * b⁻¹) = project d from
    (Quot.sound (show pslConjugateOrInverse d (b * d * b⁻¹) from ⟨b,Or.inl rfl⟩)).symm).trans he⟩

theorem local_product (D : ReferencePants R₀ P g) (i j : Fin n) (x : C₀) :
    ∃ T : Finset (curves P i j), ∀ᶠ y in 𝓝 x,
      (∀ w : curves P i j, distance y w.val < 1 / 2 → w ∈ T) ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 / 4 → avoid i j (rise s) (BorderedWP.forgetMarking P 0 y) =
        ∏ w ∈ T, rise s (distance y w.val) := by
  obtain ⟨T,hT⟩ := nearby D i j x
  refine ⟨T,?_⟩
  filter_upwards [hT] with y hy
  refine ⟨hy,fun s hs ht => ?_⟩
  rw [avoid_eq]
  apply finprod_eq_prod_of_mulSupport_subset
  intro w hw
  apply hy
  by_contra! h
  exact hw (rise_right hs (by linarith : 2 * s ≤ distance y w.val))

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
