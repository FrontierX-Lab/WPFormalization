import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanImmersion

/-! Lift regular deformations through an open marked immersion using finitely many test entries. -/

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


include Q in
theorem Agreement.lift {h : Regular u x} (ha : Agreement hr D N i h j)
    (hp : N.Positive i x) (ho : 𝓝 (toMarkedClass (u x)) ≤
      Filter.map (BorderedWP.toMarkedClass ∘ u) (𝓝 x))
    {w : ℝ → Raw} (hw : Regular w 0) (hw0 : w 0 = u x) :
    ∃ γ : ℝ → V, γ 0 = x ∧ ContDiffAt ℝ 1 γ 0 ∧
      ∀ᶠ t in 𝓝 0, toMarkedClass (w t) = toMarkedClass (u (γ t)) := by
  obtain ⟨s,hs⟩ := ha.detectors hr Q hp
  let obs (y : X₀) := fun r : s => Q.read r y
  let f := obs ∘ toMarkedClass ∘ u
  let a := obs ∘ toMarkedClass ∘ w
  have he : a 0 = f x := by simp only [f,a,Function.comp_apply,hw0]
  have hu : Represented (toMarkedClass ∘ u) x := ⟨u,h,Eventually.of_forall fun _ => rfl⟩
  have hv : Represented (toMarkedClass ∘ w) 0 := ⟨w,hw,Eventually.of_forall fun _ => rfl⟩
  have hf : ContDiffAt ℝ 1 f x := contDiffAt_pi.mpr fun r => hu.observation Q r
  have hd : HasFDerivAt f (ContinuousLinearMap.pi fun r : s =>
      fderiv ℝ (fun z => Q.read r (toMarkedClass (u z))) x) x :=
    hasFDerivAt_pi.mpr fun r => ((hu.observation Q r).differentiableAt one_ne_zero).hasFDerivAt
  have hi : ∀ v, fderiv ℝ f x v = 0 → v = 0 := by
    intro v hv'
    rw [hd.fderiv] at hv'
    exact hs v fun r hr' => congrFun hv' ⟨r,hr'⟩
  obtain ⟨ψ,hψ,hf'⟩ := Origin.Observation.left_inverse f x hf hi
  have ht : ContDiffAt ℝ 1 a 0 := contDiffAt_pi.mpr fun r => hv.observation Q r
  rw [← he] at hψ
  refine ⟨ψ ∘ a,by rw [Function.comp_apply,he,hf'.self_of_nhds],hψ.comp _ ht,?_⟩
  have he' : ∀ᶠ y in 𝓝 (toMarkedClass (u x)), y = toMarkedClass (u (ψ (obs y))) := by
    apply Eventually.filter_mono ho
    rw [eventually_map]
    filter_upwards [hf'] with z hz
    change _ = toMarkedClass (u (ψ (f z)))
    rw [hz]
    rfl
  have hq := hv.continuous.tendsto
  rw [Function.comp_apply,hw0] at hq
  exact hq.eventually he'

theorem turn_moves (ρ : Raw) (i : Fin d₀) (t : ℝ) :
    Moves D i (toMarkedClass ρ) (toMarkedClass (turn F ρ i t)) t := by
  obtain ⟨y,hy,_⟩ := Moves.exists_unique F i (toMarkedClass ρ) t
  have he : toMarkedClass (turn F ρ i t) = y := by
    apply (coords_measurable F).injective
    rw [twist_affine F _ _ _ _ (turn_eq F ρ i t),hy.affine F]
  rwa [he]


end Goldman

end Holonomy

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
