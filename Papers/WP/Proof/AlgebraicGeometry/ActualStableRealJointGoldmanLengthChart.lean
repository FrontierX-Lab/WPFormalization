import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanFrameLaw

/-! A smooth local reconstruction from finitely many lengths detects every nontrivial class. -/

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


theorem length_cob (hu : Regular u x) (v : V) (X : Mat) (hc : velocity hu v = cob (u x) X)
    (a : Word) (A : SL₂) (ha : NormalizesImageAxis (u x).val a A) :
    fderiv ℝ (fun z => physicalLength ((u z).val.hom a)) x v = 0 := by
  rw [← velocity_length hu v a A ha,hc]
  have h := trace_cob (u x) X a (generator A)
  rw [ha.2,generator_fix,sub_self] at h
  exact h

def lengths {m : ℕ} (u : V → Raw) (a : Fin m → Word) (x : V) (j : Fin m) : ℝ :=
  physicalLength ((u x).val.hom (a j))

def LengthChart (u : V → Raw) (x : V) : Prop :=
  ∃ (m : ℕ) (a : Fin m → Word) (A : Fin m → SL₂) (F : (Fin m → ℝ) → V),
    (∀ j, NormalizesImageAxis (u x).val (a j) (A j)) ∧
    DifferentiableAt ℝ F (lengths u a x) ∧
    ∀ᶠ z in 𝓝 x, F (lengths u a z) = z

theorem length_rigid (hu : Regular u x) (hl : LengthChart u x)
    {v : V} {X : Mat} (hc : velocity hu v = cob (u x) X) : v = 0 := by
  obtain ⟨m,a,A,F,hA,hF,he⟩ := hl
  have hd (j : Fin m) :=
    ((hu (a j)).length (axial_of_frame _ (A j) (hA j).1 (hA j).2)).differentiableAt one_ne_zero
  have H : HasFDerivAt (lengths u a)
      (ContinuousLinearMap.pi (fun j =>
        fderiv ℝ (fun z => physicalLength ((u z).val.hom (a j))) x)) x :=
    hasFDerivAt_pi.mpr fun j => (hd j).hasFDerivAt
  have h := (hF.hasFDerivAt.comp x H).congr_of_eventuallyEq
    (show id =ᶠ[𝓝 x] F ∘ lengths u a from he.mono fun _ h => h.symm)
  have h' := h.unique (hasFDerivAt_id _)
  have h₀ : (ContinuousLinearMap.pi (fun j =>
        fderiv ℝ (fun z => physicalLength ((u z).val.hom (a j))) x)) v = 0 :=
    funext fun j => length_cob hu v X hc _ _ (hA j)
  have hv := congrArg (fun L : V →L[ℝ] V => L v) h'
  rw [ContinuousLinearMap.comp_apply,h₀,map_zero] at hv
  exact hv.symm
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
