import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanShift

/-! Differentiating equivariance gives the velocity cocycle up to a base frame shift. -/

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


variable {U : Set ℂ} {o : ℂ} {δ : Deck G.val → ℂ → ℂ}
    {γ : Deck G.val → ℝ → ℂ} {T : Deck G.val → Deck G.val → Square → ℂ}
    {Z : ℂ → Mat} {v : RealModel (WP.dimension g n)}

def Variation (u : V → Raw) (x v : V) (U : Set ℂ) (δ : Word → ℂ → ℂ)
    (Z : ℂ → Mat) : Prop :=
  ∃ A : ℂ → ℝ → PSL2, (∀ y ∈ U, Jet (A y) (Z y)) ∧
    ∀ a y, y ∈ U → ∀ᶠ t : ℝ in 𝓝 0, A (δ a y) t = (u (x + t • v)).val.hom a * A y t

theorem equivariance (hu : Regular u x) (h : Variation u x v U δ Z)
    {a : Word} (hm : MapsTo (δ a) U U) {y : ℂ} (hy : y ∈ U) :
    Z (δ a y) = velocity hu v a + act ((u x).val.hom a) (Z y) := by
  obtain ⟨A,hA,he⟩ := h
  let c := fun t : ℝ => x + t • v
  have hd : HasDerivAt c v 0 := by
    simpa [c] using (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hγ : c 0 = x := by simp [c]
  have hz := (velocity_along hu c hγ hd a).mul (hA y hy)
  rw [Function.comp_apply,hγ] at hz
  apply (hA _ (hm hy)).unique
  exact hz.congr ((he a y hy).mono fun _ ht => ht.symm)

def based (o : ℂ) (Z : ℂ → Mat) (y : ℂ) := Z y - Z o

theorem based_equivariance (hu : Regular u x) (h : Variation u x v U δ Z)
    (o : ℂ) {a : Word} (hm : MapsTo (δ a) U U) {y : ℂ} (hy : y ∈ U) :
    based o Z (δ a y) =
      shifted (u x) (velocity hu v) (-Z o) a + act ((u x).val.hom a) (based o Z y) := by
  rw [based,equivariance hu h hm hy,based,shifted,Pi.add_apply,cob,map_neg,map_sub]
  abel

theorem based_paths (hu : Regular u x) (h : Variation u x v U δ Z)
    (hr : Regions U o δ γ T) (hs : ContDiffOn ℝ ∞ Z U) :
    pathData (u x) (shifted (u x) (velocity hu v) (-Z o))
      (fun a => based o Z ∘ γ a) (fun a b => based o Z ∘ T a b) := by
  have ht : ContDiffOn ℝ ∞ (based o Z) U := hs.sub contDiffOn_const
  have hz : based o Z o = 0 := sub_self _
  obtain ⟨_,_,ho,hδ,hγ,hT⟩ := hr
  constructor
  · intro a
    obtain ⟨ha,hm,h₀,h₁⟩ := hγ a
    refine ⟨ht.comp_contDiff ha hm,(congrArg _ h₀).trans hz,?_⟩
    change based o Z (γ a 1) = _
    rw [h₁,based_equivariance hu h _ (hδ _).1 ho,hz,map_zero,add_zero]
  intro a b
  obtain ⟨ha,hm,h₁,h₂,h₃,h₄⟩ := hT a b
  refine ⟨ht.comp_contDiff ha hm,funext (fun t => congrArg (based o Z) (h₁ t)),?_,
    funext (fun t => congrArg (based o Z) (h₃ t)),
    funext (fun t => (congrArg (based o Z) (h₄ t)).trans hz)⟩
  funext t
  exact (congrArg (based o Z) (h₂ t)).trans
    (based_equivariance hu h _ (hδ _).1 ((hγ b).2.1 t))
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
