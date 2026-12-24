import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideGate
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckTurnPlot

/-! Regularity of the chart gate from the genuine cuff coordinate functions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff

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


theorem distance_continuous (w : curves P i j) : Continuous (fun y : C₀ => distance y w.val) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  obtain ⟨c,_,_,_,hc⟩ := w.property
  have he := distance_pos (toMarkedClass σ) w
  rw [← hc,distance_rep] at he
  rw [← hc]
  have hq : Topology.IsQuotientMap (toMarkedClass (P := P) (L := 0)) := isQuotientMap_quot_mk
  refine Continuous.continuousAt (hq.continuous_iff.mpr ?_)
  exact continuous_pair_word σ c he.ne'

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {k : WithTop ℕ∞} {m : V → BorderedWP.MarkedClass P 0} {x : V}

theorem gate_regular (D : ReferencePants R₀ P g) (i j : Fin n)
    (hk : k ≤ ∞) (hm : ContinuousAt m x)
    (hf : ∀ E : ReferencePants R₀ P g, ∀ l : J₀, ContDiffAt ℝ k (cuff E l ∘ m) x) :
    ContDiffAt ℝ k (gate D i j ∘ m) x := by
  obtain ⟨T,hT⟩ := gate_local D i j (m x)
  have he : (gate D i j ∘ m) =ᶠ[𝓝 x] fun z => ∏ w ∈ T, factor D (m z) w.val :=
    (hm.eventually hT).mono fun _ h => h.2
  apply ContDiffAt.congr_of_eventuallyEq _ he
  apply contDiffAt_prod
  intro w _
  by_cases hl : listed D w.val
  · simp only [factor,hl,↓reduceIte]
    exact contDiffAt_const
  simp only [factor,hl,↓reduceIte]
  by_cases hr : distance (m x) w.val < 1 / 2
  · obtain ⟨c,hc,hp,_,hw⟩ := w.property
    have h : Function.Injective (fun _ : Unit => project c) := fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨E,I,hI⟩ := include_words D (m x) (fun _ : Unit => c) (fun _ => hc)
      (fun _ => hp) (fun _ => (congrArg (distance (m x)) hw).trans_lt hr) h
    have ha (z : V) : distance (m z) w.val = cuff E (I ()) (m z) := by
      rw [← hw,← hI (),distance_cuff]
    simp_rw [ha]
    exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).of_le hk).contDiffAt.comp x
      (((hf E (I ())).div_const (1 / 8)).sub contDiffAt_const)
  apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
  have hc : ContinuousAt (fun z => distance (m z) w.val) x :=
    (distance_continuous w).continuousAt.comp hm
  filter_upwards [hc.eventually (lt_mem_nhds (by linarith :
    2 * (1 / 8) < distance (m x) w.val))] with z hz
  exact Weak.rise_right (by norm_num) hz.le

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
