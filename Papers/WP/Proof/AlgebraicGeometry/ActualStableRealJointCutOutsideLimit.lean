import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutOutsideFinite

/-! A very short additional geodesic kills the product. -/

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

theorem avoid_zero (D : ReferencePants R₀ P g) (i j : Fin n)
    (hs : 0 < s) (ht : s ≤ 1 / 4) {c : D₀} (hc : IsAxial (c : PSL2))
    (hp : ∀ b : D₀, ∀ k : ℕ, 2 ≤ k → b ^ k ≠ c)
    (hl : physicalLength (ρ.val.hom c) ≤ s) (he : Excluded P i j c) :
    avoid i j (rise s) (toModuli ρ) = 0 := by
  let w : curves P i j := ⟨project c,c,hc,hp,he,rfl⟩
  obtain ⟨T,hT⟩ := local_product D i j (toMarkedClass ρ)
  rw [show toModuli ρ = BorderedWP.forgetMarking P 0 (toMarkedClass ρ) from rfl,
    hT.self_of_nhds.2 s hs ht]
  exact Finset.prod_eq_zero (hT.self_of_nhds.1 w (hl.trans_lt (by linarith))) (rise_left hs hl)

theorem avoid_limit (D : ReferencePants R₀ P g) (i j : Fin n)
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hp : ∀ k, 0 < b k)
    (y : U₀) : Tendsto (fun k => avoid i j (rise (b k)) y) atTop (𝓝 1) := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep y
  let x := toMarkedClass σ
  obtain ⟨T,hT⟩ := local_product D i j x
  have h (w : curves P i j) : ∀ᶠ k in atTop, rise (b k) (distance x w.val) = 1 := by
    filter_upwards [hb.eventually (gt_mem_nhds (half_pos (distance_pos x w)))] with k hk
    exact rise_right (hp k) (by linarith)
  apply tendsto_const_nhds.congr'
  filter_upwards [hb.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4)),
    (T.finite_toSet.eventually_all.mpr (fun w _ => h w))] with k hk hw
  change 1 = avoid i j (rise (b k)) (BorderedWP.forgetMarking P 0 x)
  rw [hT.self_of_nhds.2 _ (hp k) hk.le]
  exact (Finset.prod_eq_one hw).symm

end Outside

end Realizable

end Surface
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
