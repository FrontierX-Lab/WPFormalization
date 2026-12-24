import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanPath

/-! The relative Goldman cup computes the Hamilton equation in actual physical twist time. -/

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

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
    {x : RealModel (WP.dimension g n)} {i : Index (families hr)}
    {N : Scalar hr L} {j : Fin (WP.dimension g n)}


include F in
theorem hamiltonian {h : Regular u x} (ha : ∀ j, Agreement hr D N i h j)
    (hp : N.Positive i x) (ho : 𝓝 (toMarkedClass (u x)) ≤
      Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 x)) :
    N.Hamiltonian hr D i (BorderedWP.toMarkedClass ∘ u) x := by
  intro j
  obtain ⟨Q⟩ := pair_nonempty F j
  obtain ⟨γ,hγ,hd,hc⟩ := (ha j).lift hr Q hp ho (turn_regular F _ j) (turn_zero F _ j)
  have hd' := hd.differentiableAt one_ne_zero
  have he : turn F (u x) j 0 = (u ∘ γ) 0 := by rw [Function.comp_apply,hγ,turn_zero]
  obtain ⟨Z,hZ⟩ := compare_velocities Q (turn_regular F _ j) (h.comp hd hγ)
    (tangent_along F _ j) (velocity_along h γ hγ hd'.hasDerivAt) he hc
  rw [turn_zero] at hZ
  obtain ⟨R,s,hs,hm⟩ := ha j
  refine ⟨γ,s,hγ,hd',?_,hs,?_⟩
  · filter_upwards [hc] with t ht
    rw [Function.comp_apply,Function.comp_apply,← ht]
    exact turn_moves F _ _ _
  obtain ⟨A,_,hA⟩ := h.axis F j
  have ha' := hA.self_of_nhds
  intro v
  obtain ⟨X,hX,_⟩ := hm v
  obtain ⟨Y,hY,hh⟩ := hm (deriv γ 0)
  rw [hZ] at hh hY
  rw [hh,contraction F R (velocity_cocycle h v) hX _ ha' Z hY,velocity_cuff F h v _ _ ha']

theorem hamiltonian_congr {z z' : V → X₀} (h : N.Hamiltonian hr D i z x)
    (he : z =ᶠ[𝓝 x] z') : N.Hamiltonian hr D i z' x := by
  intro j
  obtain ⟨γ,s,hγ,hd,hc,hs,hf⟩ := h j
  refine ⟨γ,s,hγ,hd,?_,hs,fun v => ?_⟩
  · have ht := hd.continuousAt.tendsto
    rw [hγ] at ht
    filter_upwards [hc,ht.eventually he] with t h' he'
    rwa [← he.self_of_nhds,← he']
  have he' : cuff D j ∘ z =ᶠ[𝓝 x] cuff D j ∘ z' := he.fun_comp _
  rw [hf,he'.fderiv_eq]


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
