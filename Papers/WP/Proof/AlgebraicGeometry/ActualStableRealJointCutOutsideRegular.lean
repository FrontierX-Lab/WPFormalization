import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideFinite
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNHolonomyRegular

/-! The cutoff of all other geodesics is regular on actual holonomy charts. -/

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

open Physical.Weak Physical.Holonomy
variable {d : ℕ} {x : RealModel d} {m : RealModel d → BorderedWP.MarkedClass P 0}
  {s : ℝ}

theorem distance_regular (hm : Represented m x) (w : curves P i j) :
    ContDiffAt ℝ 1 (fun y => distance (m y) w.val) x := by
  obtain ⟨a,ha,he⟩ := hm
  obtain ⟨c,⟨b,hb,l,hl,ht⟩,hp,_,hw⟩ := w.property
  let L := classicalLift (Deck R₀.val) R₀.val.property.2
  let := classicalLift_discrete (Deck R₀.val) R₀.val.property.2
  let := classicalLift_free (Deck R₀.val) R₀.val.property.2
  have hax : IsAxial ((a x).val.hom c) :=
    marked_reference_axis_is_axial (a x) L ⟨c,b,hb,l,hl,ht,hp⟩
  apply ((ha c).length hax).congr_of_eventuallyEq
  filter_upwards [he] with y hy
  rw [← hw,← hy,distance_rep]

theorem avoid_regular (D : ReferencePants R₀ P g) (i j : Fin n)
    (hs : 0 < s) (ht : s ≤ 1 / 4) (hm : Represented m x) :
    ContDiffAt ℝ 1 (fun y => avoid i j (rise s) (BorderedWP.forgetMarking P 0 (m y))) x ∧
      ‖avoid i j (rise s) (BorderedWP.forgetMarking P 0 (m x))‖ ≤ 1 := by
  obtain ⟨T,hT⟩ := local_product D i j (m x)
  have he : (fun y => avoid i j (rise s) (BorderedWP.forgetMarking P 0 (m y))) =ᶠ[𝓝 x]
      (fun y => ∏ w ∈ T, rise s (distance (m y) w.val)) :=
    (hm.continuous.eventually hT).mono fun _ hy => hy.2 s hs ht
  constructor
  · apply ContDiffAt.congr_of_eventuallyEq _ he
    apply contDiffAt_prod
    exact fun w _ => (rise_smooth s).contDiffAt.comp x (distance_regular hm w)
  rw [hT.self_of_nhds.2 s hs ht,norm_prod]
  refine (Finset.prod_le_prod₀ (g := fun _ => (1 : ℝ)) (fun _ _ => norm_nonneg _) ?_).trans ?_
  · intro w _
    rw [Real.norm_of_nonneg (show 0 ≤ rise s (distance (m x) w.val) from
      Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  simp

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
