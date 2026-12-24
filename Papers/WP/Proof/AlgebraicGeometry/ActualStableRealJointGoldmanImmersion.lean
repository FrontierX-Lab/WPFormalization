import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanDetector
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanCoboundary

/-! Positivity makes a finite family of normalized holonomy observations immersive. -/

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
variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]

namespace Goldman



local notation "Word" => Deck G.val
local notation "Co" => (Deck G.val → Mat)


open BorderedWP

variable (Q : Pair P L)

theorem observation_cob {u : E → Raw} {x v : E} (h : Regular u x)
    (he : ∀ j, fderiv ℝ (fun z => Q.read j (toMarkedClass (u z))) x v = 0) :
    ∃ X, velocity h v = cob (u x) X := by
  let γ := fun t : ℝ => x + t • v
  have hd : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ : γ 0 = x := by simp [γ]
  have hs : ContDiffAt ℝ 1 γ 0 :=
    contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
  have hv := h.comp hs hγ
  have hu : Represented (toMarkedClass ∘ u) x := ⟨u,h,Eventually.of_forall fun _ => rfl⟩
  have hh (j) : HasDerivAt (fun t => Q.read j (toMarkedClass ((u ∘ γ) t))) 0 0 := by
    have hc : DifferentiableAt ℝ (fun z => Q.read j (toMarkedClass (u z))) (γ 0) := by
      rw [hγ]
      exact (hu.observation Q j).differentiableAt one_ne_zero
    have ht := hc.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    rw [hγ,he j] at ht
    exact ht
  have hm := normalized_zero Q hv (velocity_along h γ hγ hd) hh
  rwa [Function.comp_apply,hγ] at hm

def Agreement (D : ReferencePants G P g) (N : Scalar hr L) (i : Idx)
    {u : V → Raw} {x : V} (h : Regular u x) (j : Fin d₀) : Prop :=
  ∃ (R : Cut D j) (s : ℝ), s * s = 1 ∧ ∀ w : V,
    ∃ Y, EndCondition (u x) (ends R) (velocity h w) Y ∧ ∀ v,
      N.levi i x v w = s * pairing R (u x) (velocity h v) (velocity h w) Y

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {x : RealModel (WP.dimension g n)} {i : Index (families hr)}
    {N : Scalar hr L} {j : Fin (WP.dimension g n)}

theorem Agreement.detectors {h : Regular u x} (ha : Agreement hr D N i h j)
    (hp : N.Positive i x) :
    ∃ s : Finset (Word × Slot), ∀ v, (∀ j ∈ s,
      fderiv ℝ (fun z => Q.read j (toMarkedClass (u z))) x v = 0) → v = 0 := by
  apply Origin.Observation.finite_detectors (fun j =>
    fderiv ℝ (fun z => Q.read j (toMarkedClass (u z))) x)
  intro v hv
  by_contra hn
  obtain ⟨X,hX⟩ := observation_cob Q h hv
  obtain ⟨R,s,_,hm⟩ := ha
  obtain ⟨Y,hy,he⟩ := hm (rotation d₀ v)
  have hh := hp v hn
  rw [he v,hX,pairing_left R (velocity_cocycle _ _) hy X,mul_zero] at hh
  exact (lt_irrefl _ hh)


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
