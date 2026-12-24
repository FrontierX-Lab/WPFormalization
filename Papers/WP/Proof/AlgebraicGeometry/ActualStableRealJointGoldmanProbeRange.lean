import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeRank

/-! Identify the exact range of the normalized probes on the marked quotient. -/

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


def axialList (a b : I₀ → Pair P L) (q : X₀) : L₀ := axialAngles a b q

theorem angular_shift (h : ∀ j, Around D j (a j) (b j)) (q : X₀) (s : L₀) :
    axialList a b (shift F q s) = axialList a b q + s :=
  funext fun j => distance_shift F q (h j) s

theorem angular_gap (h : ∀ j, Around D j (a j) (b j)) {q r : X₀}
    (he : waist D q = waist D r) :
    axialList a b r - axialList a b q = raw F r - raw F q :=
  funext fun j => distance_gap F q r (h j) he

include F in
theorem probe_injective (h : ∀ j, Around D j (a j) (b j)) :
    Function.Injective (probe D a b) := by
  intro q r he
  have ht : (waist D q,axialList a b q) = (waist D r,axialList a b r) :=
    (split g n).symm.injective he
  have hw := congrArg Prod.fst ht
  have ha := angular_gap F h hw
  rw [← show axialList a b q = axialList a b r from congrArg Prod.snd ht,sub_self] at ha
  apply F.chart.injective
  apply Subtype.ext
  apply Prod.ext
  · simpa only [waist_chart F] using hw
  exact (sub_eq_zero.mp ha.symm).symm


def positiveDomain (g n : ℕ) : Set (RealModel (WP.dimension g n)) :=
  {z | ∀ j, 0 < (split g n z).1 j}

include F in
theorem probe_range (h : ∀ j, Around D j (a j) (b j)) :
    Set.range (probe D a b) = positiveDomain g n := by
  ext z
  constructor
  · rintro ⟨q,rfl⟩
    simp only [positiveDomain,mem_ofPred_eq,probe,MeasurableEquiv.apply_symm_apply,
      waist_chart F]
    exact (F.chart q).property
  intro hz
  let s := split g n z
  let q := F.chart.symm ⟨(s.1,0),hz⟩
  let t := s.2 - axialList a b q
  have hw : waist D (shift F q t) = s.1 := by
    rw [waist_chart F,shift_chart]
    simp [q]
  have ht : axialList a b (shift F q t) = s.2 := by
    rw [angular_shift F h]
    exact add_sub_cancel _ _
  refine ⟨shift F q t,?_⟩
  change (split g n).symm (waist D (shift F q t),axialList a b (shift F q t)) = z
  rw [hw,ht]
  exact (split g n).symm_apply_apply z

include F in
theorem probe_inverse (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x)
    (hp : ProbePeriods D a b m x) :
    ∃ k : V → V, ContDiffAt ℝ 1 k (probe D a b (m x)) ∧
    (∀ᶠ y in 𝓝 x, k (probe D a b (m y)) = y) ∧
    ∀ᶠ z in 𝓝 (probe D a b (m x)), probe D a b (m (k z)) = z :=
  local_inverse_rank (probe_smooth F h hm) (probe_rank F h hm hp)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
