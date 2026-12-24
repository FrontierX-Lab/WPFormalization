import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanAdjoint

/-! The logarithmic derivative of a PSL path is independent of its local SL lift. -/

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



def Jet (f : ℝ → PSL2) (X : Mat) : Prop :=
  ∃ A : ℝ → SL₂, (∀ᶠ t in 𝓝 0, proj (A t) = f t) ∧
    ∀ i j, HasDerivAt (fun t => A t i j) ((X * (A 0).val) i j) 0

namespace Jet

variable {f g : ℝ → PSL2} {X Y : Mat}

theorem congr (h : Jet f X) (he : f =ᶠ[𝓝 0] g) : Jet g X := by
  obtain ⟨A,hA,ha⟩ := h
  exact ⟨A,(hA.and he).mono fun _ hz => hz.1.trans hz.2,ha⟩

theorem const (p : PSL2) : Jet (fun _ => p) 0 := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective p
  exact ⟨fun _ => A,Eventually.of_forall fun _ => hA,fun i j =>
    by simpa using hasDerivAt_const (0 : ℝ) (A i j)⟩

theorem choose_sign (h : Jet f X) (B : SL₂) (hB : proj B = f 0) :
    ∃ A : ℝ → SL₂, A 0 = B ∧ (∀ᶠ t in 𝓝 0, proj (A t) = f t) ∧
      ∀ i j, HasDerivAt (fun t => A t i j) ((X * B.val) i j) 0 := by
  obtain ⟨A,hA,ha⟩ := h
  rcases sl_mk_eq_sign _ _ (hA.self_of_nhds.trans hB.symm) with he|he
  · subst B
    exact ⟨A,rfl,hA,ha⟩
  refine ⟨fun t => -A t,by change -A 0 = B; rw [he,neg_neg],
    hA.mono fun z hz => (projective_class_neg_eq _).trans hz,fun i j => ?_⟩
  have hh := (ha i j).neg
  rw [he,Matrix.SpecialLinearGroup.coe_neg,mul_neg,Matrix.neg_apply,neg_neg] at hh
  exact hh

theorem unique (h : Jet f X) (h' : Jet f Y) : X = Y := by
  obtain ⟨A,hA,ha⟩ := h
  obtain ⟨B,hB,hB',hb⟩ := h'.choose_sign (A 0) hA.self_of_nhds
  have hn : ∃ i j, A 0 i j ≠ 0 := by
    by_contra! hi
    have he := (A 0).property
    rw [Matrix.det_fin_two] at he
    simp [hi] at he
  obtain ⟨i,j,hij⟩ := hn
  have hz : A 0 i j + B 0 i j ≠ 0 := by
    rw [hB]
    exact fun h => hij (by linarith)
  have hc := ((ha i j).continuousAt.add (hb i j).continuousAt).eventually_ne hz
  have he : A =ᶠ[𝓝 0] B := by
    filter_upwards [hc,hA,hB'] with t ht h₁ h₂
    rcases sl_mk_eq_sign _ _ (h₁.trans h₂.symm) with h|h
    · exact h
    change A t i j + B t i j ≠ 0 at ht
    rw [h] at ht
    exact (ht (neg_add_cancel _)).elim
  have hm : X * (A 0).val = Y * (A 0).val := by
    ext k l
    exact (ha k l).unique ((hb k l).congr_of_eventuallyEq
      (he.mono fun _ h => congrArg (fun T : SL₂ => T k l) h))
  have eq := congrArg (· * ((A 0)⁻¹).val) hm
  simpa only [mul_assoc,mul_inv,mul_one] using eq

end Jet

end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
