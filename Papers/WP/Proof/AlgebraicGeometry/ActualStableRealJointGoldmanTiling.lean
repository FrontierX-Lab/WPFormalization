import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrame

/-! A finite signed tiling with framed primitives identifies the two actual integrals. -/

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


def Tiling (φ : S.Index → Model d₀ × ℂ → ℝ)
    {j : Fin d₀} (R : Cut D j) (s : ℝ) (B : V → Word → Word → Square → Mat) : Prop :=
  letI := S.finite
  ∃ (d t : ℕ) (a b : Fin d → Word) (c : Fin d → ℝ)
    (U : Fin d → S.Index → Fin t → Set ℂ) (q : Fin d → S.Index → Fin t → ℂ → ℂ)
    (σ : Fin d → S.Index → Fin t → ℝ),
    (∀ f, total f R = ∑ k, c k * f (a k) (b k)) ∧
    (∀ k l r, signed (U k l r) (q k l r) (σ k l r) ∧
      framed S φ (fun v => B v (a k) (b k)) l (U k l r) (q k l r)) ∧
    (∀ k, ∀ᵐ z : ℂ,
      (∑ l, ∑ r, localMass (U k l r) (q k l r) (wt S l) z =
        domain.indicator (fun _ => (1 : ℝ)) z) ∨
      ∀ v w, density (B v (a k) (b k)) (B w (a k) (b k)) z = 0) ∧
    (∀ l, ∀ᵐ z : ℂ, wt S l z ≠ 0 →
      ∑ k, ∑ r, c k * oriented (U k l r) (q k l r) (σ k l r) z = s)

theorem compare {j : Fin d₀} {R : Cut D j} {s : ℝ}
    {B : V → Word → Word → Square → Mat}
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hB : ∀ v g k, ContDiff ℝ ∞ (B v g k)) (hc : Tiling S φ R s B) (v w : V) :
    total (fun a b => surface (B v a b) (B w a b)) R = s * traceIntegral S φ v w := by
  let _ := S.finite
  obtain ⟨d,t,a,b,c,U,q,σ,h₁,h₂,h₃,h₄⟩ := hc
  let f k := density (B v (a k) (b k)) (B w (a k) (b k))
  let g := values S φ v w
  let m k l r := localMass (U k l r) (q k l r) (wt S l)
  let n k l r := oriented (U k l r) (q k l r) (σ k l r)
  rw [h₁]
  simp_rw [surface_eq (hB v _ _) (hB w _ _)]
  apply transfer f g c s m n
  · intro k l r
    exact transport (h₂ k l r).1 (values_integrable S h v w l)
      (coordinate_eq S (h₂ k l r).2 v w)
  · intro k
    filter_upwards [h₃ k] with z hz hne
    exact hz.resolve_right fun hz' => hne (hz' v w)
  · intro l
    filter_upwards [h₄ l] with z hz hne
    apply hz
    intro hw
    apply hne
    change wt S l z * _ = 0
    rw [hw,zero_mul]

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
