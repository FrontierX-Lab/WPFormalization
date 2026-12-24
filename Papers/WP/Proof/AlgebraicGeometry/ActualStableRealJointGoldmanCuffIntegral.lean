import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCalibratedLevi

/-! Compute the capped cuff integrals independently of the polygon, caps, and gauge. -/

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


variable {j : Fin (WP.dimension g n)}

def cuffIntegral (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (v : V) :=
  capped R (simplex (u x) (velocity hu v)) (simplex (u x) (Goldman.tangent F (u x) j))
    (peripheral_caps hu R hp v).choose (turn_caps F (u x) j R hp).choose

theorem cuff_value (hu : Regular u x) (R : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (v : V) :
    cuffIntegral F hu R hp v = fderiv ℝ (cuff D j ∘ (Z₀)) x v := by
  obtain ⟨A,_,hA⟩ := hu.axis F j
  have hc := velocity_cocycle hu v
  rw [cuffIntegral,capped_contraction F _ hA.self_of_nhds hc (straight hc)
    (straight (tangent_cocycle F _ j)) (peripheral_caps hu R hp v).choose_spec
    (turn_caps F (u x) j R hp).choose_spec,velocity_cuff F hu v _ _ hA.self_of_nhds]

theorem cuff_recut (hu : Regular u x) (R S : Cut D j)
    (hp : ∀ g ∈ ends R, Peripheral P g) (hs : ∀ g ∈ ends S, Peripheral P g) (v : V) :
    cuffIntegral F hu R hp v = cuffIntegral F hu S hs v := by
  rw [cuff_value,cuff_value]

theorem calibrated_relative (hu : Regular u x) (hx : x ∈ smoothOpen hr i) {f : V → ℝ}
    (h : RatioReadout F f (Z₀) x) (he : N.value i =ᶠ[𝓝 x] f) (j : I₀) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      (∀ᶠ t in 𝓝 0, Moves D j (toMarkedClass (u x)) (toMarkedClass (u (γ t))) t) ∧
      ∀ (R : Cut D j) (hp : ∀ g ∈ ends R, Peripheral P g) (v : V),
        let w := deriv γ 0
        N.levi i x v w = cuffIntegral F hu R hp v ∧
        ∀ I K, Caps (u x) (velocity hu v) R (segment (velocity hu v)) I →
          Caps (u x) (velocity hu w) R (segment (velocity hu w)) K →
          N.levi i x v w =
            capped R (simplex (u x) (velocity hu v)) (simplex (u x) (velocity hu w)) I K := by
  obtain ⟨γ,hγ,hs,hc,hv⟩ := calibrated_motion F hx h he j
  have hg := moving_twist F (j := j) hu hγ hs hc
  refine ⟨γ,hγ,hs,hc,fun R hp v => ⟨(hv v).trans (cuff_value F hu R hp v).symm,?_⟩⟩
  intro I K hi hk
  exact (hv v).trans (paired_motion F hu hg R v hi hk).symm

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
