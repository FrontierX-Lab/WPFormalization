import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanLifted

/-! Smooth triangles in a convex domain for a smooth action of the deck group. -/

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


def step (t : ℝ) := (1 - Real.cos (t * Real.pi)) / 2

theorem step_mem (t : ℝ) : step t ∈ Set.Icc (0 : ℝ) 1 := by
  have h := Real.cos_le_one (t * Real.pi)
  have k := Real.neg_one_le_cos (t * Real.pi)
  unfold step
  constructor <;> linarith

def interpolate (o z : ℂ) (t : ℝ) := (1 - step t) • o + step t • z

theorem interpolate_zero (o z : ℂ) : interpolate o z 0 = o := by
  simp [interpolate,step]

theorem interpolate_one (o z : ℂ) : interpolate o z 1 = z := by
  norm_num [interpolate,step]

theorem interpolate_mem {U : Set ℂ} (hu : Convex ℝ U) {o z : ℂ}
    (ho : o ∈ U) (hz : z ∈ U) (t : ℝ) : interpolate o z t ∈ U :=
  hu ho hz (sub_nonneg.mpr (step_mem t).2) (step_mem t).1 (sub_add_cancel _ _)

theorem interpolate_smooth (o : ℂ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℂ => interpolate o p.2 p.1) := by
  unfold interpolate step
  fun_prop

def chord (o : ℂ) (δ : Word → ℂ → ℂ) (a : Word) := interpolate o (δ a o)

def fan (o : ℂ) (δ : Word → ℂ → ℂ) (a b : Word) (p : Square) :=
  interpolate o (δ a (chord o δ b p.2)) p.1

theorem chord_smooth (o : ℂ) (δ : Word → ℂ → ℂ) (a : Word) :
    ContDiff ℝ ∞ (chord o δ a) := by
  unfold chord interpolate step
  fun_prop

theorem fan_smooth {U : Set ℂ} (o : ℂ) (δ : Word → ℂ → ℂ) (a b : Word)
    (ha : ContDiffOn ℝ ∞ (δ a) U) (hb : ∀ t, chord o δ b t ∈ U) :
    ContDiff ℝ ∞ (fan o δ a b) := by
  have hk : ContDiff ℝ ∞ (fun p : Square => δ a (chord o δ b p.2)) :=
    (ha.comp_contDiff (chord_smooth o δ b) hb).comp contDiff_snd
  have hs : ContDiff ℝ ∞ (fun p : Square => step p.1) := by
    unfold step
    fun_prop
  exact ((contDiff_const.sub hs).smul contDiff_const).add (hs.smul hk)

theorem fan_regions {U : Set ℂ} {o : ℂ} {δ : Word → ℂ → ℂ}
    (hu : Convex ℝ U) (ho : IsOpen U) (hz : o ∈ U)
    (hm : ∀ a, MapsTo (δ a) U U) (hd : ∀ a, ContDiffOn ℝ ∞ (δ a) U)
    (he : ∀ a b, δ (a * b) o = δ a (δ b o)) :
    Regions U o δ (chord o δ) (fan o δ) := by
  have hc' (a : Word) (t : ℝ) : chord o δ a t ∈ U :=
    interpolate_mem hu hz (hm _ hz) t
  refine ⟨hu,ho,hz,fun a => ⟨hm a,fun z h =>
    ((hd a).differentiableOn (by simp)).differentiableAt (ho.mem_nhds h)⟩,
    fun a => ⟨chord_smooth o δ a,hc' a,interpolate_zero _ _,interpolate_one _ _⟩,?_⟩
  intro a b
  refine ⟨fan_smooth o δ a b (hd a) (hc' b),
    fun p => interpolate_mem hu hz (hm a (hc' b p.2)) p.1,?_,?_,?_,?_⟩
  · intro t
    simp only [fan,chord,interpolate_zero]
  · intro t
    exact interpolate_one _ _
  · intro t
    simp only [fan,chord,interpolate_one,he]
  · intro t
    exact interpolate_zero _ _
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
