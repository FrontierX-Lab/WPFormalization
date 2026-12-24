import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPeriodAtlas

/-! Compare positive squared norms of frames with the reference weights on real smooth charts. -/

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


local notation "R₀" => comparisons hr

def FrameSize (hr : 2 < 2 * g + n)
    (E : OpenComplexLineFrames (diagram (comparisons hr)))
    (f : Index (families hr) → V → ℝ) : Prop :=
  (∀ i, ∀ y ∈ smoothOpen hr i, 0 < f i y) ∧
    ∀ a, ∀ y ∈ (charts hr).C.overlap a, y ∈ smoothOpen hr ((charts hr).C.source a) →
      f ((charts hr).C.source a) y = Complex.normSq (E.changeFrame a (c₀ y)) *
        f ((charts hr).C.target a) ((charts hr).C.arrow a y)

theorem size_log {E : OpenComplexLineFrames (diagram (comparisons hr))}
    {f : Idx → V → ℝ} (hf : FrameSize hr E f)
    (a : (charts hr).A) (hx : x ∈ (charts hr).C.overlap a)
    (hs : x ∈ smoothOpen hr ((charts hr).C.source a)) :
    Real.log (f ((charts hr).C.source a) x) =
      Real.log (f ((charts hr).C.target a) ((charts hr).C.arrow a x)) +
      normJump hr E a (c₀ x) := by
  rw [hf.2 a x hx hs,Real.log_mul,add_comm]
  · rfl
  · exact (Complex.normSq_pos.mpr (E.nonzero a _ hx)).ne'
  · exact (hf.1 _ _ ((smooth_arrow hr a hx).mp hs)).ne'

def sizeWeight (hr : 2 < 2 * g + n) (L : Fin n → ℝ)
    (f : Index (families hr) → V → ℝ) (r : Fin n → Index (families hr) → V → ℝ)
    (i : Index (families hr)) (x : V) :=
  2 * Real.pi ^ 2 * Real.log (f i x) + ∑ k, L k ^ 2 / 2 * Real.log (r k i x)

def InvariantDifference (hr : 2 < 2 * g + n) (L : Fin n → ℝ)
    (w : Index (families hr) → V → ℝ) : Prop :=
  ∀ a, ∀ y ∈ (charts hr).C.overlap a, y ∈ smoothOpen hr ((charts hr).C.source a) →
    w ((charts hr).C.source a) y - (referenceMetrics hr).weight L ((charts hr).C.source a) y =
      w ((charts hr).C.target a) ((charts hr).C.arrow a y) -
        (referenceMetrics hr).weight L ((charts hr).C.target a) ((charts hr).C.arrow a y)

theorem invariant_size {f : Idx → V → ℝ} {r : Fin n → Idx → V → ℝ}
    (hf : FrameSize hr (detLine R₀ (frames hr)) f)
    (ht : ∀ k, FrameSize hr (cotangent hr k) (r k)) :
    InvariantDifference hr L (sizeWeight hr L f r) := by
  intro a y hy hs
  have h := (referenceMetrics hr).transform hr L a (c₀ y)
    ⟨hy,(valid_iff hr _ _).mpr hs⟩
  rw [ContinuousLinearEquiv.symm_apply_apply] at h
  change (referenceMetrics hr).weight L ((charts hr).C.source a) y =
    (referenceMetrics hr).weight L ((charts hr).C.target a) ((charts hr).C.arrow a y) + _ at h
  simp only [h,sizeWeight,size_log hf a hy hs,size_log (ht _) a hy hs,mul_add,
    Finset.sum_add_distrib,SmoothCurves.jump]
  abel

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
