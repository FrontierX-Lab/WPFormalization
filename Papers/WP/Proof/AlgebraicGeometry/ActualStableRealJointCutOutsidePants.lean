import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideInclude

/-! The active pair and all other short primitive classes in one pants decomposition. -/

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

open Physical Physical.Surgery
local notation "J₀" => Fin (WP.dimension g n)


def listed (D : ReferencePants R₀ P g) (w : allClasses R₀) : Prop :=
  ∃ k, project (D.axis k).deck = w

theorem distance_cuff (D : ReferencePants R₀ P g) (k : J₀) (x : C₀) :
    distance x (project (D.axis k).deck) = cuff D k x := by
  exact (congrArg (fun y => distance y (project (D.axis k).deck)) (rep_class x).symm).trans
    (distance_rep (rep x) _)

theorem different {D : ReferencePants R₀ P g} {k : J₀} (hk : BasedWaist D k i j)
    (w : curves P i j) : project (D.axis k).deck ≠ w.val := by
  obtain ⟨d,_,_,he,hd⟩ := w.property
  obtain ⟨b,hb,hk'⟩ := hk
  intro h
  exact he (P.generator i) b (pslConjugateOrInverse_equivalence.refl _) hb
    (project_match (hd.trans (h.symm.trans (congrArg project hk'))))

theorem full_pants (D : ReferencePants R₀ P g) (k : J₀) (hk : BasedWaist D k i j)
    (x : C₀) (hx : cuff D k x < 1 / 2) :
    ∃ (E : ReferencePants R₀ P g) (l : J₀), BasedWaist E l i j ∧
      (E.axis l).deck = (D.axis k).deck ∧
      ∀ w : curves P i j, distance x w.val < 1 / 2 → listed E w.val := by
  classical
  let T := {w : curves P i j | distance x w.val < 1 / 2}
  obtain ⟨s,hs⟩ := nearby D i j x
  have ht : T.Finite := s.finite_toSet.subset fun w hw => hs.self_of_nhds w hw
  let _ := ht.to_subtype
  choose a ha hp _ he using fun w : T => w.val.property
  let f : Option T → D₀ := fun o => Option.elim o (D.axis k).deck a
  have hf : Function.Injective (fun t => project (f t)) := by
    rintro (_|u) (_|v) h
    · rfl
    · exact (different hk v.val (h.trans (he v))).elim
    · exact (different hk u.val (h.symm.trans (he u))).elim
    · exact congrArg some (Subtype.ext (Subtype.ext ((he u).symm.trans (h.trans (he v)))))
  have ha' : ∀ t, IsAxial (f t : PSL2)
    | none => ⟨_,(D.axis k).isometry,_,(D.axis k).period_pos,(D.axis k).translates⟩
    | some u => ha u
  have hp' : ∀ t, ∀ c : D₀, ∀ m : ℕ, 2 ≤ m → c ^ m ≠ f t
    | none => (D.axis k).primitive
    | some u => hp u
  have hl : ∀ t, distance x (project (f t)) < 1 / 2
    | none => (distance_cuff D k x).trans_lt hx
    | some u => (congrArg (distance x) (he u)).trans_lt u.property
  obtain ⟨E,I,hI⟩ := include_words D x f ha' hp' hl hf
  refine ⟨E,I none,?_,hI none,fun w hw => ?_⟩
  · obtain ⟨b,hb,hk'⟩ := hk
    exact ⟨b,hb,(hI none).trans hk'⟩
  · let u : T := ⟨w,hw⟩
    exact ⟨I (some u),(congrArg project (hI (some u))).trans (he u)⟩

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
