import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPullback

/-! A differential atlas with signed multiplicities and possibly collapsed cells. -/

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


def CellAtlas (φ : S.Index → Model d₀ × ℂ → ℝ)
    {j : Fin d₀} (R : Cut D j) (s : ℝ)
    (T : Word → Word → Square → ℂ) (Ω : V → ℂ → ℂ →L[ℝ] Mat) : Prop :=
  letI := S.finite
  ∃ (d t : ℕ) (a b : Fin d → Word) (c : Fin d → ℝ)
    (U : Fin d → S.Index → Fin t → Set ℂ) (q : Fin d → S.Index → Fin t → ℂ → ℂ)
    (σ : Fin d → S.Index → Fin t → ℝ),
    (∀ f, total f R = ∑ k, c k * f (a k) (b k)) ∧
    (∀ k l r, signed (U k l r) (q k l r) (σ k l r) ∧
      ∀ p ∈ U k l r, ∃ m : PSL2, ∀ v w,
        let B := T (a k) (b k)
        let z := Complex.measurableEquivRealProd p
        Ω v (B z) (fderiv ℝ B z (Complex.measurableEquivRealProd w)) =
          act m (deformation J₀ (φ l) (c₀ v) (c₀ x, q k l r p) (fderiv ℝ (q k l r) p w))) ∧
    (∀ k, ∀ᵐ z : ℂ,
      (∑ l, ∑ r, localMass (U k l r) (q k l r) (wt S l) z =
        domain.indicator (fun _ => (1 : ℝ)) z) ∨
      rankDrop (T (a k) (b k)) (Complex.measurableEquivRealProd z)) ∧
    (∀ l, ∀ᵐ z : ℂ, wt S l z ≠ 0 →
      ∑ k, ∑ r, c k * oriented (U k l r) (q k l r) (σ k l r) z = s)


theorem tiling_of_atlas {j : Fin d₀} {R : Cut D j} {s : ℝ}
    {U : Set ℂ} {T : Word → Word → Square → ℂ} {Ω : V → ℂ → ℂ →L[ℝ] Mat}
    {H : V → ℂ → Mat} (hd : ∀ v y, y ∈ U → HasFDerivAt (H v) (Ω v y) y)
    (ht : ∀ a b, ContDiff ℝ ∞ (T a b) ∧ ∀ y, T a b y ∈ U)
    (ha : CellAtlas S φ R s T Ω) :
    Tiling S φ R s (fun v a b => H v ∘ T a b) := by
  let _ := S.finite
  obtain ⟨d,t,a,b,c,U',q,σ,h₁,h₂,h₃,h₄⟩ := ha
  refine ⟨d,t,a,b,c,U',q,σ,h₁,?_,?_,h₄⟩
  · intro k l r
    refine ⟨(h₂ k l r).1,?_⟩
    intro p hp
    obtain ⟨m,hm⟩ := (h₂ k l r).2 p hp
    refine ⟨m,fun v w => ?_⟩
    rw [pullback_part (hd v) (ht _ _).1 (ht _ _).2]
    exact hm v w
  intro k
  filter_upwards [h₃ k] with p hp
  exact hp.imp_right (fun hr v w => zero_flux (hd v) (hd w) (ht _ _).1 (ht _ _).2 hr)
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
