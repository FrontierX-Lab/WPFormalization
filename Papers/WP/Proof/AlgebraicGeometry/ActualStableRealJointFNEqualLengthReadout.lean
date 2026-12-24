import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNGlobalOrigin
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPhysicalHamiltonian

/-! A regular readout for equal-length pairs detects the true twist velocities. -/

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
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "L₀" => (Fin (pantsDimension g n) → ℝ)

open scoped Manifold
namespace Origin

local notation "Test" => Set ((V → X₀) × V)

def Readout (S : Test) : Prop :=
  ∀ u x, (u,x) ∈ S → ∀ v y, (v,y) ∈ S → logs D (u x) = logs D (v y) →
    ∃ φ : V × V → L₀, ContDiffAt ℝ 1 φ (x,y) ∧
      ∀ᶠ p in 𝓝 (x,y), logs D (u p.1) = logs D (v p.2) →
        φ p = raw F (v p.2) - raw F (u p.1)

def paired (D : ReferencePants G P g) (u : V → X₀) (θ : V → L₀) (z : V) : V :=
  (split g n).symm ((fun i => cuff D i (u z)),θ z)

theorem paired_length (u : V → X₀) (θ : V → L₀) (z : V) (i : Fin d₀) :
    (split g n (paired D u θ z)).1 i = cuff D i (u z) := by
  rw [paired,MeasurableEquiv.apply_symm_apply]

theorem paired_regular (u : V → X₀) (θ : V → L₀) (x : V)
    (hc : ∀ i, ContDiffAt ℝ 1 (cuff D i ∘ u) x) (hθ : ContDiffAt ℝ 1 θ x) :
    ContDiffAt ℝ 1 (paired D u θ) x := by
  apply contDiffAt_pi.mpr
  intro j
  obtain ⟨b,rfl⟩ := (ordered d₀).surjective j
  cases b with
  | inl i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (paired D u θ z)).1 i) x
    simp only [paired_length]
    exact hc i
  | inr i =>
    change ContDiffAt ℝ 1 (fun z => (split g n (paired D u θ z)).2 i) x
    simp only [paired,MeasurableEquiv.apply_symm_apply]
    exact contDiffAt_pi.mp hθ i

theorem moved {x y : X₀} {t : ℝ} {i : Fin d₀} (h : Moves D i x y t) :
    logs D x = logs D y ∧ (∀ j, cuff D j y = cuff D j x) ∧
    ∀ j, raw F y j = raw F x j + if j = i then t else 0 := by
  obtain ⟨σ,hσ,rfl⟩ := h
  have ht := F.actualTwist _ _ _ _ hσ
  rw [rep_class] at ht
  have he (j : Fin d₀) : cuff D j (BorderedWP.toMarkedClass σ) = cuff D j x := by
    rw [← chart_length F,← chart_length F,ht]
  exact ⟨funext fun j => congrArg Real.log (he j).symm,he,fun j => by rw [raw,ht]; rfl⟩

theorem paired_twist (u : V → X₀) (θ : V → L₀) (x : V)
    (h : ∀ᶠ z in 𝓝 x, logs D (u x) = logs D (u z) →
      θ z = raw F (u z) - raw F (u x))
    (j : Fin d₀) {z : V} {t : ℝ} (ht : Moves D j (u x) (u z) t)
    (hz : logs D (u x) = logs D (u z) → θ z = raw F (u z) - raw F (u x)) :
    paired D u θ z = paired D u θ x + t • twist j := by
  obtain ⟨he,hc,hw⟩ := moved F ht
  apply (split g n).injective
  apply Prod.ext
  · funext i
    rw [split_length g n (_ + _),Pi.add_apply,Pi.smul_apply,← split_length g n (twist j),
      split_twist_left,smul_zero,add_zero,← split_length g n (paired D u θ x),
      paired_length,paired_length,hc]
  funext i
  rw [split_twist g n (_ + _),Pi.add_apply,Pi.smul_apply,← split_twist g n (twist j),
    split_twist_right,← split_twist g n (paired D u θ x),paired,paired,
    MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]
  simp [hz he,h.self_of_nhds rfl,hw]

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
