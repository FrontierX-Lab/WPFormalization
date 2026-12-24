import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAdjacentWords

/-! Derive full real rank directly from the period Gram identity before choosing any potential. -/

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


open scoped ComplexConjugate
variable {a b : Fin (WP.dimension g n) → Pair P L}


theorem period_energy {l t : I₀ → V → ℝ} (h : RealPeriods l t x) {v : V} (hv : v ≠ 0) :
    0 < (∑ j, measuredD l x v j * conj (measuredD t x v j)).im := by
  obtain ⟨R,k,Q,hR,hq,he⟩ := h
  rw [he]
  change 0 < (hpair (periodMatrix R Q) (measuredD t x v)).im
  rw [gram_energy hR]
  obtain ⟨j,hj⟩ := hq v hv
  exact Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _)
    ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩

theorem measured_rank (hs : ContDiffAt ℝ 1 (paired D m θ) x)
    (hp : RealPeriods (measurements D m) (fun j z => θ z j) x) :
    Function.Injective (fderiv ℝ (paired D m θ) x) := by
  intro v w hv
  let z := v - w
  have hz : fderiv ℝ (paired D m θ) x z = 0 :=
    (map_sub _ _ _).trans (sub_eq_zero.mpr hv)
  by_contra hh
  apply (period_energy hp (sub_ne_zero.mpr hh)).ne'
  rw [Complex.im_sum]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨h₁,h₂⟩ := phase_derivative hs z j
  rw [hz,Pi.zero_apply] at h₁ h₂
  change (measuredD _ x z j * conj (measuredD _ x z j)).im = 0
  rw [Complex.mul_im,Complex.conj_im,Complex.conj_re]
  simp only [measuredD,h₁,h₂,zero_div,zero_mul,mul_zero,add_zero]

def axialAngles (a b : I₀ → Pair P L) (q : X₀) (j : I₀) :=
  axialDistance (a j) (b j) q

def probe (D : ReferencePants G P g) (a b : I₀ → Pair P L) (q : X₀) : V :=
  (split g n).symm (waist D q,axialAngles a b q)

def ProbePeriods (D : ReferencePants G P g) (a b : I₀ → Pair P L) (m : V → X₀) (x : V) :=
  RealPeriods (measurements D m) (fun j => axialDistance (a j) (b j) ∘ m) x

include F in
theorem probe_smooth (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x) :
    ContDiffAt ℝ 1 (probe D a b ∘ m) x :=
  paired_regular m (axialAngles a b ∘ m) x (hm.cuff_regular F)
    (contDiffAt_pi.mpr fun j => distance_regular (h j).1.1 hm)

include F in
theorem probe_rank (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x)
    (hp : ProbePeriods D a b m x) :
    Function.Injective (fderiv ℝ (probe D a b ∘ m) x) :=
  measured_rank (m := m) (θ := axialAngles a b ∘ m) (probe_smooth F h hm) hp

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
