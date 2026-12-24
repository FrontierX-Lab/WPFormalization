import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckDiskJordan

/-! Place both specified labels while straightening the interior Jordan circle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Filter Metric
open scoped Topology ComplexConjugate

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
namespace Monodromy

open WP.CircleLift

open scoped Manifold ContDiff UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Local.BorderedSource WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Topology.PlanarJordanBridge
open Physical.Holonomy.Goldman.Periods.Filling
open Physical.Holonomy.Goldman.Periods.Filling.Developing


namespace DiskTurn

open scoped unitInterval Pointwise
variable {M : Type} [TopologicalSpace M] [T2Space M]
variable {R : CofiniteSurfaceGroup} {n : ℕ} (P : PeripheralSystem R.val n)
variable (E : CompleteSurface R.val ≃ₜ M)
local notation "p" => E ∘ referenceProjection R
local notation "Word" => Deck R.val
local notation "L₀" => classicalLift (Deck R.val) (And.right (Subtype.property R.val))
local notation "Δ₀" => linearGroup R.val

variable {a : PSLAxis R.val} (s : CutSides a) (φ : ℂ → M) (hφ : _root_.Topology.IsOpenEmbedding φ)
variable (ρ : Circle ≃ₜ Circle)
variable (hr : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
    φ (ρ (circleParam u.val)))

variable {A : ℂ ≃ₜ ℂ}
    (hA : ∀ u : I, E (referenceProjection R (a.axis (u.val * a.period))) =
      φ (A (circleParam u.val)))

omit [T2Space M] in
include hA in
theorem avoids {x : ℂ} (hx : φ x ∉ range p) : ‖A.symm x‖ ≠ 1 := by
  intro h
  let w : Circle := ⟨A.symm x,mem_sphere_zero_iff_norm.mpr h⟩
  obtain ⟨t,ht,he⟩ := circleParam_surjOn (mem_univ w)
  have he' := hA ⟨t,ht⟩
  change p _ = φ (A (circleParam t)) at he'
  rw [he] at he'
  exact hx ⟨_,he'.trans (congrArg φ (A.apply_symm_apply x))⟩

omit [T2Space M] in
include hA in
theorem frame {x y u v : ℂ} (hx : φ x ∉ range p) (hy : φ y ∉ range p) (hxy : x ≠ y)
    (hu : ‖u‖ ≠ 1) (hv : ‖v‖ ≠ 1) (huv : u ≠ v)
    (h₁ : ‖A.symm x‖ < 1 ↔ ‖u‖ < 1) (h₂ : ‖A.symm y‖ < 1 ↔ ‖v‖ < 1) :
    ∃ (H : ℂ ≃ₜ ℂ) (K : Set ℂ) (ρ : Circle ≃ₜ Circle),
      IsCompact K ∧ EqOn H id Kᶜ ∧ (∀ w : I, p (a.axis (w.val * a.period)) =
        (φ ∘ H.symm) (ρ (circleParam w.val))) ∧
      (∀ᶠ z in 𝓝 x, H z = u + (z-x)) ∧ (∀ᶠ z in 𝓝 y, H z = v + (z-y)) := by
  have hi {x y : ℂ} (hne : x ≠ y) : Injective ![x,y] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | simp [hne,Ne.symm hne] at h
  have ha := avoids E φ hA hx
  have hb := avoids E φ hA hy
  obtain ⟨H,K,hK,hH,hS,hm⟩ := round_marks A ![x,y] ![u,v] (hi hxy) (hi huv)
    (fun i => by fin_cases i <;> first | exact ha | exact hb)
    (fun i => by fin_cases i <;> first | exact hu | exact hv)
    (fun i => by fin_cases i <;> first | exact h₁ | exact h₂)
  let F := A.trans H
  have he : F '' sphere (0:ℂ) 1 = sphere (0:ℂ) 1 := by
    change (H ∘ A) '' _ = _
    rw [Set.image_comp]
    exact hS
  have hF (z : ℂ) : z ∈ sphere (0 : ℂ) 1 ↔ F z ∈ sphere (0 : ℂ) 1 :=
    (F.injective.mem_set_image (s := sphere (0:ℂ) 1) (a := z)).symm.trans (by rw [he])
  refine ⟨H,K,F.subtype hF,hK,hH,fun w => ?_,hm 0,hm 1⟩
  exact (hA w).trans (congrArg φ (H.symm_apply_apply _).symm)

end DiskTurn
end Monodromy
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Surface.Sphere
