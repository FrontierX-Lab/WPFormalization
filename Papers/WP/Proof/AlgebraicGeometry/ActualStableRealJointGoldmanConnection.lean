import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLocalFrame

/-! Variation of the Maurer–Cartan form in an equivariant family of local frames. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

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


def connection (A : ℝ × ℂ → SL₂) (z w : ℂ) (t : ℝ) : Mat :=
  ((A (t, z))⁻¹).val * slice (mat A) (0, w) (t, z)

theorem connection_identity (A : ℝ × ℂ → SL₂) (z w : ℂ) (t : ℝ) :
    slice (mat A) (0, w) (t, z) = mat A (t, z) * connection A z w t := by
  rw [connection,mat,← mul_assoc,mul_inv,one_mul]

theorem connection_smooth {A : ℝ × ℂ → SL₂} {z : ℂ} (h : ContDiffAt ℝ ∞ (mat A) (0, z))
    (w : ℂ) : ContDiffAt ℝ ∞ (connection A z w) 0 := by
  have hd : ContDiffAt ℝ ∞ (slice (mat A) (0, w)) (0, z) :=
    (h.fderiv_right (show ∞ + 1 ≤ ∞ by simp)).clm_apply contDiffAt_const
  have hi : ContDiffAt ℝ ∞ (fun p => ((A p)⁻¹).val) (0, z) := by
    simp_rw [← adj_inv]
    exact adjLinear.contDiff.contDiffAt.comp _ h
  have ht : ContDiffAt ℝ ∞ (fun t : ℝ => (t, z)) 0 :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((matrixProduct.contDiff.contDiffAt.comp _ hi).clm_apply hd).comp 0 ht

theorem connection_derivative {U : ℂ → ℝ → PSL2} {A : ℝ × ℂ → SL₂} {z : ℂ}
    (h : LocalFrame U z A) (w : ℂ) :
    fderiv ℝ (velocityField U) z w =
      act (proj (A (0, z))) (deriv (connection A z w) 0) := by
  have hd := (connection_smooth h.self_of_nhds.1 w).differentiableAt (by simp)
  rw [← fderiv_apply_one_eq_deriv]
  exact field_derivative h w hd (Eventually.of_forall (connection_identity A z w))

def FrameFamily (u : V → Raw) (x : V) (U : V → ℂ → ℝ → PSL2) : Prop :=
  (∀ v a y, y ∈ half → ∀ᶠ t : ℝ in 𝓝 0,
    U v (deckMap (u x) a y) t = (u (x + t • v)).val.hom a * U v y t) ∧
  ∀ v y, y ∈ half → ∃ A, LocalFrame (U v) y A

variable {U : RealModel (WP.dimension g n) → ℂ → ℝ → PSL2}

theorem variation_family (h : FrameFamily u x U) (v : V) :
    ContDiffOn ℝ ∞ (velocityField (U v)) half ∧
      Variation u x v half (deckMap (u x)) (velocityField (U v)) := by
  refine ⟨?_,U v,?_,h.1 v⟩
  · intro y hy
    obtain ⟨A,ha⟩ := h.2 v y hy
    exact (field_smooth ha).contDiffWithinAt
  intro y hy
  obtain ⟨A,ha⟩ := h.2 v y hy
  exact field_jet ha

theorem patch_of_connection {p : ℂ} {q : ℂ → ℂ} {l : S.Index}
    (hq : DifferentiableAt ℝ q p) (m : PSL2)
    (h : ∀ v : V, ∃ A : ℝ × ℂ → SL₂, LocalFrame (U v) p A ∧ proj (A (0, p)) = m ∧
      ∀ w, deriv (connection A p w) 0 =
        deformation J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w)) :
    Patch S φ (fun v => velocityField (U v)) l p q := by
  refine ⟨hq,m,fun v w => ?_⟩
  obtain ⟨A,ha,hm,he⟩ := h v
  rw [connection_derivative ha,hm,he]
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
