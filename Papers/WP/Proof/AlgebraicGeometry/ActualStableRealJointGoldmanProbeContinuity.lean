import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanProbeRange

/-! Use a section at fixed angles to prove continuity and chart openness. -/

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


include F in
theorem angles_continuous (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x)
    (hp : ProbePeriods D a b m x) : ContinuousAt (axialList a b) (m x) := by
  obtain ⟨k,hk,he,hv⟩ := probe_inverse F h hm hp
  let r (q : X₀) := (split g n).symm (waist D q,axialList a b (m x))
  have hs : ContDiffAt ℝ 1 (fun l : L₀ => (split g n).symm (l,axialList a b (m x)))
      (waist D (m x)) := split_smooth contDiffAt_id contDiffAt_const
  have hr : ContinuousAt r (m x) := hs.continuousAt.comp (waist_continuous F).continuousAt
  let v := m ∘ k ∘ r
  have ht : ContinuousAt v (m x) := by
    have hc : ContinuousAt m (k (r (m x))) := by
      change ContinuousAt m (k (probe D a b (m x)))
      rw [he.self_of_nhds]
      exact hm.continuous
    exact hc.comp (f := k ∘ r) (hk.continuousAt.comp (f := r) hr)
  have hu := (raw_continuous F).continuousAt (x := m x)
  have hw : ContinuousAt (fun z => axialList a b (m x) + (raw F z - raw F (v z))) (m x) :=
    continuousAt_const.add (hu.sub ((raw_continuous F).continuousAt.comp ht))
  apply hw.congr
  filter_upwards [hr.eventually hv] with q hq
  have hd : (waist D (v q),axialList a b (v q)) = (waist D q,axialList a b (m x)) :=
    (split g n).symm.injective hq
  have ha := angular_gap F h (show waist D (v q) = waist D q from congrArg Prod.fst hd)
  rw [← ha,← show axialList a b (v q) = axialList a b (m x) from congrArg Prod.snd hd]
  exact add_sub_cancel _ _

include F in
theorem probe_continuous (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x)
    (hp : ProbePeriods D a b m x) : ContinuousAt (probe D a b) (m x) := by
  let q := (waist D (m x),axialList a b (m x))
  have hs : ContDiffAt ℝ 1 (fun z : L₀ × L₀ => (split g n).symm (z.1,z.2)) q :=
    split_smooth contDiffAt_fst contDiffAt_snd
  exact hs.continuousAt.comp (f := fun z => (waist D z,axialList a b z))
    ((waist_continuous F).continuousAt.prodMk
    (angles_continuous F h hm hp))

include F in
theorem probe_open (h : ∀ j, Around D j (a j) (b j)) (hm : Represented m x)
    (hp : ProbePeriods D a b m x) :
    Filter.map m (𝓝 x) = 𝓝 (m x) := by
  apply le_antisymm hm.continuous.tendsto
  let _ : Nonempty X₀ := ⟨m x⟩
  have hv := Function.leftInverse_invFun (probe_injective F h)
  exact open_factor (b := Function.invFun (probe D a b)) hm.continuous
    (probe_continuous F h hm hp)
    (Eventually.of_forall hv) (probe_smooth F h hm) (probe_rank F h hm hp)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
