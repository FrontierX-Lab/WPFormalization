import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointLiouvilleCartan

/-! From moving Cartan frames in ordinary chart coordinates to the actual comparison. -/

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


open scoped UpperHalfPlane

def MovingPatch (φ : S.Index → Model d₀ × ℂ → ℝ) (U : V → ℂ → ℝ → PSL2)
    (l : S.Index) (p : ℂ) (q : ℂ → ℂ) : Prop :=
  letI := S.finite
  locus S.cover l (q p) ∧ DifferentiableAt ℝ q p ∧
  ∃ m : PSL2, ∀ v : V, ∃ A : ℝ × ℂ → SL₂, LocalFrame (U v) p A ∧ proj (A (0, p)) = m ∧
    ∀ w, CartanPath J₀ (φ l) (c₀ v) (c₀ x, q p) (fderiv ℝ q p w) (connection A p w)

theorem patch_of_moving {U : V → ℂ → ℝ → PSL2} {p : ℂ} {q : ℂ → ℂ} {l : S.Index}
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hc : MovingPatch S φ U l p q) : Patch S φ (fun v => velocityField (U v)) l p q := by
  let _ := S.finite
  obtain ⟨hl,hq,m,hm⟩ := hc
  apply patch_of_connection S hq m
  intro v
  obtain ⟨A,ha,he,hg⟩ := hm v
  exact ⟨A,ha,he,fun w => (cartan_variation (h.1 l) (h.2 l _ hl).1 (hg w)).deriv⟩

def ChartTiling (Valid : S.Index → ℂ → (ℂ → ℂ) → Prop)
    {j : Fin d₀} (R : Cut D j) (s : ℝ)
    (ρ : Raw) (o : ℍ) : Prop :=
  let T := fan o (deckMap ρ)
  letI := S.finite
  ∃ (d t : ℕ) (a b : Fin d → Word) (c : Fin d → ℝ)
    (U : Fin d → S.Index → Fin t → Set ℂ) (q : Fin d → S.Index → Fin t → ℂ → ℂ)
    (σ : Fin d → S.Index → Fin t → ℝ),
    (∀ f, total f R = ∑ k, c k * f (a k) (b k)) ∧
    (∀ k l r, signed (U k l r) (q k l r) (σ k l r) ∧
      ∀ p ∈ U k l r, ∃ h : ℂ → ℂ,
        let B := T (a k) (b k)
        q k l r =ᶠ[𝓝 p] h ∘ B ∘ Complex.measurableEquivRealProd ∧
          Valid l (B (Complex.measurableEquivRealProd p)) h) ∧
    (∀ k, ∀ᵐ z : ℂ,
      (∑ l, ∑ r, localMass (U k l r) (q k l r) (wt S l) z =
        domain.indicator (fun _ => (1 : ℝ)) z) ∨
      rankDrop (T (a k) (b k)) (Complex.measurableEquivRealProd z)) ∧
    (∀ l, ∀ᵐ z : ℂ, wt S l z ≠ 0 →
      ∑ k, ∑ r, c k * oriented (U k l r) (q k l r) (σ k l r) z = s)

variable {Valid : S.Index → ℂ → (ℂ → ℂ) → Prop}
    {U : RealModel (WP.dimension g n) → ℂ → ℝ → PSL2}

theorem tessellation_of_charts {j : Fin d₀} {R : Cut D j} {s : ℝ} {ρ : Raw} {o : ℍ}
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hg : ∀ l p q, Valid l p q → MovingPatch S φ U l p q)
    (ht : ChartTiling S Valid R s ρ o) :
    Tessellation S φ R s ρ o (fun v => velocityField (U v)) := by
  let _ := S.finite
  obtain ⟨d,t,a,b,c,W,q,σ,h₁,h₂,h₃,h₄⟩ := ht
  refine ⟨d,t,a,b,c,W,q,σ,h₁,?_,h₃,h₄⟩
  intro k l r
  refine ⟨(h₂ k l r).1,?_⟩
  intro p hp
  obtain ⟨h',he,hh⟩ := (h₂ k l r).2 p hp
  exact ⟨h',he,patch_of_moving S h (hg _ _ _ hh)⟩

theorem uniformizing_of_frames
    (h : letI := S.finite; Hyperbolic S.curvature φ)
    (hf : FrameFamily u x U)
    (hg : ∀ l p q, Valid l p q → MovingPatch S φ U l p q)
    (hp : ∀ p ∈ half, ∃ l q, 0 < wt S l (q p) ∧ Valid l p q)
    (ht : ∀ a : M.geometricAut, ∃ o : ℍ, ∀ j : Fin d₀, ∃ (R : Cut D j) (s : ℝ),
      s * s = 1 ∧ ends R = [] ∧ ChartTiling S Valid R s (moved C a u x) o) :
    Uniformizing S D C φ u := by
  refine ⟨fun v => velocityField (U v),variation_family hf,?_,?_⟩
  · intro p hq
    obtain ⟨l,q,hw,hv⟩ := hp p hq
    exact ⟨l,q,hw,patch_of_moving S h (hg _ _ _ hv)⟩
  intro a
  obtain ⟨o,ho⟩ := ht a
  refine ⟨o,fun j => ?_⟩
  obtain ⟨R,s,hs,he,hq⟩ := ho j
  exact ⟨R,s,hs,he,tessellation_of_charts S h hg hq⟩
end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
