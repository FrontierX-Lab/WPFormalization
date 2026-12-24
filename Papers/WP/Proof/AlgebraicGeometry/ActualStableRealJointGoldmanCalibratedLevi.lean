import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCalibratedComparison

/-! Recover the full Levi form in calibrated cuff coordinates from the finite entry ratios. -/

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


theorem calibrated_readout {f : V → ℝ} (h : RatioReadout F f m x) :
    ∃ T, RealReadout f (measurements D m) T x ∧ angles T =ᶠ[𝓝 x] raw F ∘ m := by
  obtain ⟨T,ht,ha⟩ := intrinsic_readout F (ratio_readout F h)
  have hl : measurements D (calibrated F ∘ m) = measurements D m := by
    funext j z
    exact congrFun (calibrated_waist F (m z)) j
  rw [hl] at ht
  refine ⟨T,ht,?_⟩
  filter_upwards [ha] with z hz
  rw [hz]
  change ((intrinsicFN F).chart (calibrated F (m z))).val.2 = (F.chart (m z)).val.2
  rw [calibrated_chart]

def angleVelocity (m : V → X₀) (x v : V) (j : I₀) :=
  dir v (fun z => raw F (m z) j) x

theorem measured_angle (ha : angles T =ᶠ[𝓝 x] raw F ∘ m) (v : V) (j : I₀) :
    dir v (Physical.Liouville.realPart (T j)) x = angleVelocity F m x v j := by
  have he : Physical.Liouville.realPart (T j) =ᶠ[𝓝 x] fun z => raw F (m z) j :=
    ha.mono fun _ hy => congrFun hy j
  exact congrArg (fun A : V →L[ℝ] ℝ => A v) (he.fderiv_eq (𝕜 := ℝ))

theorem calibrated_levi (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f m x) (he : N.value i =ᶠ[𝓝 x] f) (v w : V) :
    N.levi i x v w =
      ∑ j, (fderiv ℝ (cuff D j ∘ m) x v * angleVelocity F m x w j -
        fderiv ℝ (cuff D j ∘ m) x w * angleVelocity F m x v j) := by
  obtain ⟨T,ht,ha⟩ := calibrated_readout F h
  obtain ⟨A,hg⟩ := generated_of_readout (real_readout (real_congr ht he)).1
  have hl := (measurements_regular ht).1
  rw [levi_generated hx hg (fun j => (hl j).differentiableAt one_ne_zero)]
  apply Finset.sum_congr rfl
  intro j _
  rw [measured_angle F ha,measured_angle F ha]
  rfl

theorem calibrated_motion (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f m x) (he : N.value i =ᶠ[𝓝 x] f) (j : I₀) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      (∀ᶠ t in 𝓝 0, Moves D j (m x) (m (γ t)) t) ∧
      ∀ v, N.levi i x v (deriv γ 0) = fderiv ℝ (cuff D j ∘ m) x v := by
  obtain ⟨T,ht,ha⟩ := calibrated_readout F h
  obtain ⟨hl,hs⟩ := measurements_regular ht
  have hd := paired_regular m (angles T) x hl hs
  have hm : RealPeriods (measurements D m) (fun j z => angles T z j) x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hz⟩ := ht
    exact hz.self_of_nhds.1
  have hi := measured_rank hd hm
  obtain ⟨γ,hγ,hg,hp,hv⟩ := phase_curve hd hi j
  have hc := regular_curve hd hi hγ hg.continuousAt hp
  refine ⟨γ,hγ,hc,?_,fun v => ?_⟩
  · have hy := hg.continuousAt.tendsto
    rw [hγ] at hy
    filter_upwards [hy.eventually ha,hp] with t ht hq
    apply phase_moves F _ hq
    intro _
    rw [ht,ha.self_of_nhds]
    rfl
  rw [calibrated_levi F hx h he]
  have h₁ (k : I₀) : fderiv ℝ (cuff D k ∘ m) x (deriv γ 0) = 0 := by
    change dir (deriv γ 0) (measurements D m k) x = 0
    rw [(phase_derivative hd _ k).1,hv,← split_length g n (twist j) k,split_twist_left]
  have h₂ (k : I₀) : angleVelocity F m x (deriv γ 0) k = if k = j then 1 else 0 := by
    rw [← measured_angle F ha]
    change dir (deriv γ 0) (fun z => angles T z k) x = _
    rw [(phase_derivative hd _ k).2,hv,← split_twist g n (twist j) k,split_twist_right]
  simp only [h₁,h₂,zero_mul,sub_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
