import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPrimitive

/-! A primitive transforms by the periods of the adjoint-valued differential. -/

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


variable {U : Set ℂ} {o : ℂ} {Ω : ℂ → ℂ →L[ℝ] Mat} {H : ℂ → Mat}

def period (Ω : ℂ → ℂ →L[ℝ] Mat) (c : ℝ → ℂ) : Mat :=
  ∫ t in (0 : ℝ)..1, Ω (c t) (deriv c t)

theorem integral_edge (hs : ContDiffOn ℝ ∞ H U)
    (h : ∀ y ∈ U, HasFDerivAt H (Ω y) y) {c : ℝ → ℂ}
    (hc : ContDiff ℝ ∞ c) (hm : ∀ t, c t ∈ U) :
    period Ω c = H (c 1) - H (c 0) := by
  have hd (t : ℝ) := (h _ (hm t)).comp_hasDerivAt t
    ((hc.differentiable (by simp) t).hasDerivAt)
  have hi : IntervalIntegrable (deriv (H ∘ c)) volume 0 1 :=
    ((hs.comp_contDiff hc hm).continuous_deriv (by simp)).intervalIntegrable _ _
  have he : deriv (H ∘ c) = fun t => Ω (c t) (deriv c t) := funext fun t => (hd t).deriv
  rw [he] at hi
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) hi

theorem transform (hU : Convex ℝ U) (ho : IsOpen U) (hz : o ∈ U)
    (h : ∀ y ∈ U, HasFDerivAt H (Ω y) y) (h₀ : H o = 0)
    (δ : ℂ → ℂ) (a : PSL2) (hm : MapsTo δ U U)
    (hd : ∀ y ∈ U, DifferentiableAt ℝ δ y)
    (he : ∀ y ∈ U, ∀ w, Ω (δ y) (fderiv ℝ δ y w) = act a (Ω y w)) :
    ∀ y ∈ U, H (δ y) = H (δ o) + act a (H y) := by
  let L := LinearMap.toContinuousLinearMap (act a)
  have ha (y) (hy : y ∈ U) := (h _ (hm hy)).comp y (hd _ hy).hasFDerivAt
  have hb (y) (hy : y ∈ U) := (L.hasFDerivAt.comp y (h _ hy)).const_add (H (δ o))
  have hq : EqOn (H ∘ δ) (fun y => H (δ o) + L (H y)) U := by
    apply hU.eqOn_of_fderivWithin_eq
      (fun y hy => (ha y hy).differentiableAt.differentiableWithinAt)
      (fun y hy => (hb y hy).differentiableAt.differentiableWithinAt)
      ho.uniqueDiffOn _ hz
    · simp [h₀]
    intro y hy
    rw [(ha _ hy).hasFDerivWithinAt.fderivWithin (ho.uniqueDiffOn _ hy),
      (hb _ hy).hasFDerivWithinAt.fderivWithin (ho.uniqueDiffOn _ hy)]
    ext1 w
    exact he y hy w
  exact fun _ hy => hq hy

def Regions (U : Set ℂ) (o : ℂ) (δ : Word → ℂ → ℂ)
    (γ : Word → ℝ → ℂ) (T : Word → Word → Square → ℂ) : Prop :=
  Convex ℝ U ∧ IsOpen U ∧ o ∈ U ∧
  (∀ g, MapsTo (δ g) U U ∧ ∀ y ∈ U, DifferentiableAt ℝ (δ g) y) ∧
  (∀ g, ContDiff ℝ ∞ (γ g) ∧ (∀ t, γ g t ∈ U) ∧ γ g 0 = o ∧ γ g 1 = δ g o) ∧
  ∀ g k, ContDiff ℝ ∞ (T g k) ∧ (∀ z, T g k z ∈ U) ∧
    (∀ t, T g k (t,0) = γ g t) ∧
    (∀ t, T g k (1,t) = δ g (γ k t)) ∧
    (∀ t, T g k (t,1) = γ (g*k) t) ∧
    (∀ t, T g k (0,t) = o)

theorem normalized (ρ : Raw) (W : Co)
    {δ : Word → ℂ → ℂ} {γ : Word → ℝ → ℂ} {T : Word → Word → Square → ℂ}
    (h : Regions U o δ γ T) (hs : ContDiffOn ℝ ∞ H U)
    (hd : ∀ y ∈ U, HasFDerivAt H (Ω y) y) (h₀ : H o = 0)
    (he : ∀ g y, y ∈ U → ∀ w, Ω (δ g y) (fderiv ℝ (δ g) y w) = act (ρ.val.hom g) (Ω y w))
    (hp : ∀ g, period Ω (γ g) = W g) :
    pathData ρ W (fun g => H ∘ γ g) (fun g k => H ∘ T g k) := by
  obtain ⟨hU,ho,hz,hδ,hγ,hT⟩ := h
  have hu (g : Word) : H (δ g o) = W g := by
    have ht := hp g
    rw [integral_edge hs hd (hγ g).1 (hγ g).2.1,(hγ g).2.2.2,(hγ g).2.2.1,h₀,sub_zero] at ht
    exact ht
  constructor
  · intro g
    exact ⟨hs.comp_contDiff (hγ g).1 (hγ g).2.1,(congrArg H (hγ g).2.2.1).trans h₀,
      (congrArg H (hγ g).2.2.2).trans (hu g)⟩
  intro g k
  obtain ⟨ht,hm,h₁,h₂,h₃,h₄⟩ := hT g k
  refine ⟨hs.comp_contDiff ht hm,funext (fun t => congrArg H (h₁ t)),?_,
    funext (fun t => congrArg H (h₃ t)),funext (fun t => (congrArg H (h₄ t)).trans h₀)⟩
  funext t
  change H (T g k (1,t)) = move (ρ.val.hom g) (W g) (H ∘ γ k) t
  rw [h₂,
    transform hU ho hz hd h₀ _ _ (hδ g).1 (hδ g).2 (he g) _ ((hγ k).2.1 t),hu g]
  rfl

end Periods
end Goldman
end Holonomy
end Physical
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
