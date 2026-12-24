import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNPathComparison

/-! An injective differential has a regular local left inverse for the measured quantities. -/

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


namespace Observation

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

theorem left_inverse (f : E → H) (x : E) (h : ContDiffAt ℝ 1 f x)
    (hi : ∀ v, fderiv ℝ f x v = 0 → v = 0) :
    ∃ ψ : H → E, ContDiffAt ℝ 1 ψ (f x) ∧ ∀ᶠ z in 𝓝 x, ψ (f z) = z := by
  let D := fderiv ℝ f x
  obtain ⟨A,hA⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.mpr hi)
  let B := A.toContinuousLinearMap
  let I := ContinuousLinearEquiv.refl ℝ E
  have he : B.comp D = I.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    exact DFunLike.congr_fun hA v
  have hd : HasFDerivAt (B ∘ f) (I.toContinuousLinearMap) x := by
    rw [← he]
    exact B.hasFDerivAt.comp x (h.differentiableAt one_ne_zero).hasFDerivAt
  have hs := (B.contDiff.contDiffAt.comp x h : ContDiffAt ℝ 1 (B ∘ f) x)
  refine ⟨hs.localInverse hd one_ne_zero ∘ B,?_,(hs.hasStrictFDerivAt' hd
    one_ne_zero).eventually_left_inverse⟩
  exact (hs.to_localInverse hd one_ne_zero).comp (f x) B.contDiff.contDiffAt

theorem finite_detectors {I : Type} (f : I → E →L[ℝ] ℝ)
    (h : ∀ v : E, (∀ i, f i v = 0) → v = 0) :
    ∃ s : Finset I, ∀ v, (∀ i ∈ s, f i v = 0) → v = 0 := by
  classical
  let U := fun i => {x : E | f i x ≠ 0}
  have ho (i) : IsOpen (U i) := isOpen_ne_fun (f i).continuous continuous_const
  have hc : Metric.sphere (0 : E) 1 ⊆ ⋃ i, U i := by
    intro v hv
    by_contra hn
    have hz := h v fun i => not_not.mp fun he => hn (mem_iUnion.mpr ⟨i,he⟩)
    simp [hz] at hv
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U ho hc
  refine ⟨s,fun v hv => ?_⟩
  by_contra hn
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hs hu)
  obtain ⟨hi',hi''⟩ := mem_iUnion.mp hi
  exact hi'' (by rw [map_smul,hv i hi',smul_zero])

end Observation

end Origin

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
