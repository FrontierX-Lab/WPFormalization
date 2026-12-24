import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanRankDrop

/-! A single genuine local chart controls every re-marking, including critical points. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise

variable {g n : ℕ} {hr : 2 < 2 * g + n}
  {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : ClassicalFNCoordinates D L)
  {M : WPSource.GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P L M)

local notation "d₀" => WP.dimension g n
local notation "V" => RealModel (WP.dimension g n)
local notation "X₀" => BorderedWP.MarkedClass P L
local notation "Word" => Deck G.val
local notation "Raw" => BorderedWP.MarkedRepresentation P L
local notation "Idx" => Index (families hr)

variable {u : RealModel (WP.dimension g n) → BorderedWP.MarkedRepresentation P L}
  {x : RealModel (WP.dimension g n)} {j : Fin (WP.dimension g n)}
  {m : RealModel (WP.dimension g n) → BorderedWP.MarkedClass P L}

local notation "Z₀" => BorderedWP.toMarkedClass ∘ u

theorem regular_cuff_invariant {α : Type*} (B : FreeGroup α ≃* Word)
    (hd : d₀ = 1) (R : Cut D j) (hp : ∀ t ∈ ends R, Peripheral P t)
    (hm : Represented m x)
    (hf : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ m) x))
    (b : MappingClass P M) (v w : V) :
    cuffPairing (intrinsicFN F) (BorderedWP.move P L C b ∘ m) x v w =
      cuffPairing (intrinsicFN F) m x v w := by
  let _ := C.action
  obtain ⟨u, hu, he⟩ := hm
  have hu' : (BorderedWP.toMarkedClass ∘ u) =ᶠ[𝓝 x] m := he
  have hf' : Function.Injective
      (fderiv ℝ (coords (intrinsicFN F) ∘ (BorderedWP.toMarkedClass ∘ u)) x) := by
    rw [(hu'.fun_comp (coords (intrinsicFN F))).fderiv_eq]
    exact hf
  have hi : BorderedWP.move P L C 1 ∘ (BorderedWP.toMarkedClass ∘ u) =
      BorderedWP.toMarkedClass ∘ u := funext fun _ => one_smul _ _
  have h := cuff_moved F C B hd hu hf' R hp 1 v w
  rw [hi] at h
  rw [← cuff_germ (intrinsicFN F) (hu'.fun_comp (BorderedWP.move P L C b)),
    ← cuff_germ (intrinsicFN F) hu', cuff_moved F C B hd hu hf' R hp b, h]

theorem cuff_invariant {α : Type*} (B : FreeGroup α ≃* Word)
    (hd : d₀ = 1) (R : Cut D j) (hp : ∀ t ∈ ends R, Peripheral P t)
    (hm : Represented m x) (b : MappingClass P M) (v w : V) :
    cuffPairing (intrinsicFN F) (BorderedWP.move P L C b ∘ m) x v w =
      cuffPairing (intrinsicFN F) m x v w := by
  let _ := C.action
  by_cases hf : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ m) x)
  · exact regular_cuff_invariant F C B hd R hp hm hf b v w
  let q := BorderedWP.move P L C b ∘ m
  have hq : Represented q x := hm.move C b
  by_cases ht : Function.Injective (fderiv ℝ (coords (intrinsicFN F) ∘ q) x)
  · have he : BorderedWP.move P L C b⁻¹ ∘ q = m := funext fun z => inv_smul_smul b (m z)
    have h := regular_cuff_invariant F C B hd R hp hq ht b⁻¹ v w
    rw [he] at h
    exact h.symm
  exact (cuff_rank_drop _ hd ((intrinsic_regular F hq).differentiableAt one_ne_zero)
    ht v w).trans (cuff_rank_drop _ hd ((intrinsic_regular F hm).differentiableAt one_ne_zero)
      hf v w).symm

open Leading.Fixed Leading.Fixed.Full

theorem four_cuff_invariant {L : Fin 4 → ℝ} {E : fourSurface.Decomposition}
    (F : ClassicalFNCoordinates E L) {M : WPSource.GeometricMarkingGroup fourSurface.P}
    (C : BorderedWP.InversePrecompositionAction fourSurface.P L M)
    {m : RealModel 1 → BorderedWP.MarkedClass fourSurface.P L} {x : RealModel 1}
    (hm : Represented m x) (b : MappingClass fourSurface.P M) (v w : RealModel 1) :
    cuffPairing (sectionFN F (zero_is_section (intrinsicFN F)))
      (BorderedWP.move fourSurface.P L C b ∘ m) x v w =
        cuffPairing (intrinsicFN F) m x v w := by
  obtain ⟨⟨B⟩, R, hp⟩ := four_deck ⟨E⟩
  rw [cuff_zero_origin]
  exact cuff_invariant F C B rfl R hp hm b v w

end Physical.Holonomy.Goldman.Periods

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
