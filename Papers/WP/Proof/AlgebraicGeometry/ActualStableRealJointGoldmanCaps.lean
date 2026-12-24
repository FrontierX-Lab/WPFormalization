import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanTestCurves

/-! The relative boundary correction is the flux of a cap with identified sides. -/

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


def cap (X : Mat) (a : ℝ → Mat) (p : Square) := p.1 • X + (1 - p.1) • a p.2

def CapData (g : PSL2) (U : Mat) (a : ℝ → Mat) (B : Square → Mat) : Prop :=
  ContDiff ℝ ∞ B ∧
    (B ∘ fun t => (0,t)) = a ∧
    (B ∘ fun t => (1,t)) = (fun _ => B (1,0)) ∧
    (B ∘ fun t => (t,1)) = move g U (B ∘ fun t => (t,0)) ∧
    B (0,0) = 0

theorem conical {X U : Mat} {g : PSL2} {a : ℝ → Mat} (ha : ContDiff ℝ ∞ a)
    (h₀ : a 0 = 0) (h₁ : a 1 = U) (hx : U = X - act g X) :
    CapData g U a (cap X a) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold cap
    fun_prop
  · funext t
    simp [cap]
  · funext t
    simp [cap]
  · funext t
    simp only [cap,Function.comp_apply,h₀,h₁,smul_zero,add_zero,move,map_smul,hx]
    module
  simp [cap,h₀]

theorem cap_flux {g : PSL2} {U T : Mat} {a b : ℝ → Mat} {B H : Square → Mat}
    (ha : CapData g U a B) (hb : CapData g T b H) :
    surface B H = -(line a b + trace U (act g (H (1,0)))) := by
  have hf : ContDiff ℝ ∞ (B ∘ fun t => (t,0)) := ha.1.comp (by fun_prop)
  have hk : ContDiff ℝ ∞ (H ∘ fun t => (t,0)) := hb.1.comp (by fun_prop)
  rw [stokes ha.1 hb.1,ha.2.1,hb.2.1,ha.2.2.1,hb.2.2.1,ha.2.2.2.1,hb.2.2.2.1,
    move_line _ _ _ hf hk hb.2.2.2.2, Function.comp_apply]
  have hz : line (fun _ => B (1,0)) (fun _ => H (1,0)) = 0 := by simp [line,trace]
  rw [hz]
  ring

theorem cap_end {g : PSL2} {U : Mat} {a : ℝ → Mat} {B : Square → Mat}
    (h : CapData g U a B) : U = B (1,0) - act g (B (1,0)) := by
  have hs : B (1,1) = U + act g (B (1,0)) := congrFun h.2.2.2.1 1
  have ht : B (1,1) = B (1,0) := congrFun h.2.2.1 1
  exact (eq_sub_iff_add_eq.mpr (hs.symm.trans ht))

variable {j : Fin (WP.dimension g n)} {ρ : BorderedWP.MarkedRepresentation P L}
    {U T : Deck G.val → Mat} {a b : Deck G.val → ℝ → Mat}
    {B H : Deck G.val → Deck G.val → Square → Mat}

def capped (R : Cut D j) (B H : Word → Word → Square → Mat)
    (I K : Word → Square → Mat) :=
  total (fun g k => surface (B g k) (H g k)) R + ((ends R).map fun g => surface (I g) (K g)).sum

theorem capped_pairing (R : Cut D j) (hu : pathData ρ U a B) (ht : pathData ρ T b H)
    {I K : Word → Square → Mat}
    (hi : ∀ g ∈ ends R, CapData (ρ.val.hom g) (U g) (a g) (I g))
    (hk : ∀ g ∈ ends R, CapData (ρ.val.hom g) (T g) (b g) (K g)) :
    EndCondition ρ (ends R) T (fun g => K g (1,0)) ∧
      capped R B H I K = pairing R ρ U T (fun g => K g (1,0)) := by
  refine ⟨fun g hg => cap_end (hk g hg),?_⟩
  rw [← relative_periods hu ht,relativeFlux,capped,sub_eq_add_neg]
  congr 1
  have hn (l : List ℝ) : -l.sum = (l.map Neg.neg).sum := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih,add_comm]
  rw [hn,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro g hg
  exact cap_flux (hi g hg) (hk g hg)

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
