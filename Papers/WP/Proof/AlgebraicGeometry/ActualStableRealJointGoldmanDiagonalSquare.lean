import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAxialDistance

/-! Read cuff lengths and twists from two positive projective entry squares per axis. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}

open SmoothCurves WPSource
open WP.V5.Local.BorderedSource WP.V5.BoundaryRelabelProposal

open scoped MatrixGroups
open WP.V5.Local.BasedCarrier WP.V5.Local.BorderedWP.TraceCoordinates
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Stage1.MarkedPantsFamilyProposal WP.V5.Task2.CriticalMoving
open WP.V5.Spectral.ParabolicPairProof

namespace Holonomy
local notation "axialDiagonal" => WP.Geometry.HyperbolicModel.Axial.diagonal
local notation "SL₂" => SL(2, ℝ)
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

namespace Goldman
namespace Periods
open scoped Matrix.Norms.Elementwise



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)



open Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP



variable {hr} {N : Scalar hr L} {i : Index (families hr)}
    {x : RealModel (WP.dimension g n)}
    {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {hu : Regular u x}
    (S : Relative.Symbol (Physical.Liouville.weight N i) (complexify (WP.dimension g n) x))
    {φ : S.Index → Model (WP.dimension g n) × ℂ → ℝ}

local notation "c₀" => complexify (WP.dimension g n)
local notation "J₀" => Hermitian.J (WP.dimension g n)


open Origin Observation
local notation "Slots" => Fin (2 * WP.dimension g n)
local notation "Z₀" => BorderedWP.toMarkedClass ∘ u


local notation "Z" => Model (WP.dimension g n) × Model (WP.dimension g n)
local notation "I₀" => Fin (WP.dimension g n)
local notation "Δ" => diagonalMap (WP.dimension g n)
variable {A : (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {T : Fin (WP.dimension g n) → (Model (WP.dimension g n) × Model (WP.dimension g n)) → ℂ}
    {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}
    {θ : RealModel (WP.dimension g n) → Fin (pantsDimension g n) → ℝ}


local notation "M₀" => BorderedWP.Moduli P L
variable {J : Identification g C} {H : BorderedWP.Moduli P L → ℝ}


local notation "up" => ((0,1,0,1) : Slot)
variable {Q R : Pair P L}


local notation "topEntry" => ((0,0,0,0) : Slot)

def axisSquare (Q : Pair P L) (q : X₀) := Q.read (Q.a,topEntry) q

include F in
theorem axis_exp {j : I₀} (h : Q.a = (D.axis j).deck) (q : X₀) :
    axisSquare Q q = Real.exp (cuff D j q) := by
  let u := Q.normalizedRep q
  have hu : toMarkedClass u = q := (Q.normalized q).choose_spec.1
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b u := (Q.normalized q).choose_spec.2
  obtain ⟨l,B,hl,_,ha,_⟩ := hn
  have hc : cuff D j q = l := by
    rw [← hu,← Origin.chart_length F,F.actualLength,← h,ha]
    exact (translationLength_diagonal _).trans (abs_of_pos hl)
  change Holonomy.test topEntry (u.val.hom Q.a) = _
  change u.val.hom Q.a = proj (axialDiagonal l) at ha
  rw [ha,test_proj,hc]
  change axialDiagonal l 0 0 * axialDiagonal l 0 0 = _
  have hv : axialDiagonal l 0 0 = Real.exp (l / 2) := by
    simp [WP.Geometry.HyperbolicModel.Axial.diagonal,Matrix.SpecialLinearGroup.diag2,
      Matrix.SpecialLinearGroup.diag2n]
  rw [hv,← Real.exp_add,add_halves]

def complexLength (f : Z → ℂ) (z : Z) := Complex.log (f z)
def complexAngle (f : Z → ℂ) (z : Z) := Complex.log (f z) / 2

include F in
theorem length_value {j : I₀} (h : Q.a = (D.axis j).deck) {q : X₀}
    {z : Z} {f : Z → ℂ} (he : f z = (axisSquare Q q : ℂ)) :
    complexLength f z = (cuff D j q : ℂ) := by
  rw [complexLength,he,axis_exp F h,← Complex.ofReal_log (Real.exp_pos _).le,Real.log_exp]

theorem angle_value (h : R.a = Q.a) {q : X₀} {z : Z} {f : Z → ℂ}
    (he : f z = (upperSquare Q R q : ℂ)) :
    complexAngle f z = (axialDistance Q R q : ℂ) := by
  rw [complexAngle,he,← Complex.ofReal_log (upper_square_pos h q).le,
    axialDistance,Complex.ofReal_div,Complex.ofReal_ofNat]

theorem axis_angles {a b : I₀ → Pair P L} {v : I₀ → Z → ℂ}
    (h : ∀ j, Around D j (a j) (b j))
    (he : ∀ᶠ y in 𝓝 x, ∀ j, v j (Δ y) = (upperSquare (a j) (b j) (m y) : ℂ)) :
    Aligned F m (angles (fun j => complexAngle (v j))) x := by
  apply aligned_of_words F h
  filter_upwards [he] with y hy
  intro j
  exact (congrArg Complex.re (angle_value (h j).1.1 (hy j))).trans (Complex.ofReal_re _)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
