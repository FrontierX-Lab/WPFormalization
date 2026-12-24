import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMeasuredAtlas

/-! Measure a normalized axial displacement using a projectively invariant upper entry. -/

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

def upperSquare (Q R : Pair P L) (q : X₀) := Q.read (R.b,up) q

def axialDistance (Q R : Pair P L) (q : X₀) := Real.log (upperSquare Q R q) / 2

theorem upper_square_pos (h : R.a = Q.a) (q : X₀) : 0 < upperSquare Q R q := by
  let u := Q.normalizedRep q
  have hn : ActualMarkedFrickePairNormalized Q.a Q.b u := (Q.normalized q).choose_spec.2
  obtain ⟨l,C,hl,_,ha,_⟩ := hn
  obtain ⟨B,_,ht,hb⟩ := (Liftable.const (x := (0 : ℝ))
    (u.val.hom R.b)).positive (R.second u)
  have he := hb.self_of_nhds
  have hne := R.upper_ne u l (B 0) hl (h.symm ▸ ha) he ht.le
  change 0 < Holonomy.test up (u.val.hom R.b)
  rw [← he,test_proj]
  exact mul_self_pos.mpr hne

theorem distance_regular (h : R.a = Q.a) (hm : Represented m x) :
    ContDiffAt ℝ 1 (axialDistance Q R ∘ m) x :=
  ((hm.observation Q (R.b,up)).log (upper_square_pos h (m x)).ne').div_const 2

theorem distance_read {v : Raw} (hv : ActualMarkedFrickePairNormalized Q.a Q.b v) :
    upperSquare Q R (toMarkedClass v) = Holonomy.test up (v.val.hom R.b) := by
  have he : Q.normalizedRep (toMarkedClass v) = v :=
    actual_marked_fricke_pair_normalized_unique Q.a Q.b _ _
      (Q.normalized _).choose_spec.2 hv (Q.normalized _).choose_spec.1
  rw [upperSquare,Pair.read,he]

theorem diagonal_upper (p : PSL2) (t : ℝ) :
    Holonomy.test up (proj (axialDiagonal t) * p * (proj (axialDiagonal t))⁻¹) =
      Real.exp (2 * t) * Holonomy.test up p := by
  obtain ⟨B,hB⟩ := QuotientGroup.mk_surjective p
  have hp : proj B = p := hB
  let A := axialDiagonal t * B * (axialDiagonal t)⁻¹
  have he : proj (axialDiagonal t) * p * (proj (axialDiagonal t))⁻¹ = proj A := by
    rw [← hp,← map_inv,← map_mul,← map_mul]
  have hh := axial_diagonal_frame_upper_entry t A
  have hv : (axialDiagonal t)⁻¹ * A * axialDiagonal t = B := by unfold A; group
  rw [hv,Real.exp_neg] at hh
  have ha : A 0 1 = Real.exp t * B 0 1 := by
    rw [hh,← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul]
  rw [he,← hp,test_proj,test_proj,two_mul,Real.exp_add]
  change A 0 1 * A 0 1 = _ * (B 0 1 * B 0 1)
  rw [ha]
  ring

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
