import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideDeck

/-! Products over geodesics in the physical marked chart and on moduli. -/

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


def distance (x : C₀) : allClasses R₀ → ℝ :=
  Quot.lift (fun d => Quot.lift (fun σ : X₀ => physicalLength (σ.val.hom d))
    (by
      rintro σ τ ⟨u,hu⟩
      rw [hu]
      simpa only [inv_inv] using (physicalLength_conjugate (σ.val.hom d) u⁻¹).symm) x)
    (by
      rintro a b ⟨c,h | h⟩ <;> obtain ⟨σ,rfl⟩ := Quot.exists_rep x <;>
        change physicalLength (σ.val.hom a) = physicalLength (σ.val.hom b)
      · rw [h,map_mul,map_mul,map_inv,physicalLength_conjugate]
      · rw [h,map_mul,map_mul,map_inv,map_inv,physicalLength_conjugate,physicalLength_inv])

theorem distance_rep (d : D₀) :
    distance (toMarkedClass ρ) (project d) = physicalLength (ρ.val.hom d) := rfl

theorem distance_pos (x : C₀) (w : curves P i j) : 0 < distance x w.val := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  obtain ⟨d,⟨a,ha,l,hl,ht⟩,hp,_,he⟩ := w.property
  rw [← he]
  change 0 < physicalLength (σ.val.hom d)
  let L := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  have hax : IsAxial (σ.val.hom d) :=
    marked_reference_axis_is_axial σ L ⟨d,a,ha,l,hl,ht,hp⟩
  obtain ⟨b,hb,r,hr,ht'⟩ := hax
  exact lt_of_lt_of_eq hr (psl_period_eq_translationLength _ b hb _ hr ht')

def avoid (i j : Fin n) (f : ℝ → ℝ) (y : U₀) : ℝ :=
  Quot.lift (fun σ : X₀ =>
    ∏ᶠ w : curves P i j, f (distance (toMarkedClass σ) w.val)) (by
      rintro σ τ ⟨e,he,u,hu⟩
      have ha (w : allClasses R₀) :
          distance (toMarkedClass τ) w = distance (toMarkedClass σ) (reindex e w) := by
        obtain ⟨d,rfl⟩ := Quot.exists_rep w
        change physicalLength (τ.val.hom d) = physicalLength (σ.val.hom (e d))
        rw [hu]
        simpa only [inv_inv] using physicalLength_conjugate (σ.val.hom (e d)) u⁻¹
      symm
      refine (finprod_congr (g := fun w : curves P i j =>
        f (distance (toMarkedClass σ) (act i j e he.1 w).val)) ?_).trans ?_
      · exact fun w => congrArg f (ha w.val)
      exact finprod_comp_equiv (act i j e he.1)
        (f := fun w => f (distance (toMarkedClass σ) w.val))) y

theorem avoid_eq (i j : Fin n) (f : ℝ → ℝ) (x : C₀) :
    avoid i j f (BorderedWP.forgetMarking P 0 x) =
      ∏ᶠ w : curves P i j, f (distance x w.val) := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  rfl

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
