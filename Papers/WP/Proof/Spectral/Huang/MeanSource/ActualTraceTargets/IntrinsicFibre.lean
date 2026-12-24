import Papers.WP.Proof.Spectral.RegularizedOrbitalTail.CountBound
import Papers.WP.Proof.Geometry.CoherentSL.Chosen
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibreFromLengths
import Papers.WP.Proof.Local.BorderedSource.NativeCoreDoubleGeometry
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.IntrinsicFibreCoreTransport

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Spectral.ActualTraceReview
open WP WP.External WP.Critical.PrimitivePacking
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedWP
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Stage1
open WP.Geometry.HyperbolicModel

/-- Pointwise primitive counting and full-filling length bounds on the
actual same-source bordered family. -/
theorem native_intrinsic_filling_inputs {P : PsiTheory}
    {G : WeilPeterssonGeometry.{u, v} P} {H : HyperbolicCurveGeometry.{u, v, w} G}
    {A : AmbientRealization H} {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W)
    (M : HuangBorderedModuliFamily.{u, v, w} G) (native : NativeBorderedFamilySource S M) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (h a k : ℕ) (hs : Stable h (a + k)) (x : Fin k → ℝ)
      (hx : ∀ i, 0 < x i) (X : G.Moduli h (a + k) (carrierBoundaryLengths a x)),
      let N := M.realize h a k hs x hx X
      (∀ (T : ℝ), 0 ≤ T →
        ((N.model.curves.short T).card : ℝ) ≤
          C * (carrierComplexity h a k : ℝ) * Real.exp T) ∧
      (∀ α : N.model.curves.Primitive, FullFilling N.model N.boundary α →
        (∑ i, x i) ≤ 2 * N.model.curves.length α ∧
          (carrierComplexity h a k : ℝ) ≤ 2 * N.model.curves.length α / Real.pi) := by
  obtain ⟨C, hC, hCbound⟩ := OrbitalGaussian.primitiveCountBound_linear_exp
  refine ⟨4 * Real.pi * C, by positivity, ?_⟩
  intro h a k hs x hx X
  let L := carrierBoundaryLengths a x
  let E := (S.typeSource h (a + k) hs).toOriginal L (carrier_lengths_nonnegative a x hx)
  obtain ⟨ρ, hρ⟩ := Quot.exists_rep (E.symm X)
  have hX : nativeSourcePoint S h a k hs x hx ρ = X := by
    change E (toModuli ρ) = X
    rw [show toModuli ρ = E.symm X from hρ, E.apply_symm_apply]
  dsimp only
  rw [← hX]
  let Γ := markedImage ρ
  let N := nativeAt S M h a k hs x hx ρ
  let N₀ := native.core h a k hs x hx ρ
  let l := CoherentLift.surfaceLift Γ
  obtain ⟨o, ho⟩ := ρ.property.core_interior_nonempty
  obtain ⟨hGeo, hBoundary, hArea⟩ := nativeCore_geometry_from_boundary N₀ N.boundary l
    ρ.property.core_interior_nonempty ρ.property.core_finite
  have hEuler : N.model.negativeEuler = carrierComplexity h a k := by
    have hke : N.model.boundaries = k := by
      simpa only [Fintype.card_fin] using (Fintype.card_congr N.boundaryIndex).symm
    have hEq := N.model.euler_eq
    rw [N.genus_eq, N.cusps_eq, hke] at hEq
    unfold carrierComplexity
    omega
  have hm : (1 : ℝ) ≤ (N.model.negativeEuler : ℝ) := by
    rw [hEuler]
    have hst := hs
    unfold Stable at hst
    exact_mod_cast (show 1 ≤ carrierComplexity h a k by unfold carrierComplexity; omega)
  have hArea₁ : 1 ≤ 4 * Real.pi * (N.model.negativeEuler : ℝ) := by
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr hm) Real.pi_pos.le]
  change (∀ T : ℝ, 0 ≤ T → ((N.model.curves.short T).card : ℝ) ≤ _) ∧
    (∀ α : N.model.curves.Primitive, FullFilling N.model N.boundary α → _)
  refine ⟨?_, ?_⟩
  · intro T hT
    have hcard := native_short_card_bound N₀ l T o ho hGeo hBoundary hArea
    calc
      _ ≤ (primitiveCountBound (4 * Real.pi * (N.model.negativeEuler : ℝ)) T : ℝ) := by
        exact_mod_cast hcard
      _ ≤ C * (4 * Real.pi * (N.model.negativeEuler : ℝ)) * Real.exp T :=
        hCbound _ hArea₁ T hT
      _ = _ := by rw [hEuler]; ring
  · intro α hα
    have hLengths : boundaryLength N.boundary ≤ 2 * N.model.curves.length α ∧
        (N.model.negativeEuler : ℝ) ≤ 2 * N.model.curves.length α / Real.pi :=
      native_complete_core_filling_lengths N₀ W N.boundary l o ho hGeo hBoundary hArea α hα
    have hPerimeter : boundaryLength N.boundary = ∑ i, x i := by
      calc
        _ = ∑ i, N.model.curves.length (N.boundary.curve (N.boundaryIndex i)) :=
          (Equiv.sum_comp N.boundaryIndex _).symm
        _ = _ := Finset.sum_congr rfl (fun i _ => N.length_eq i)
    exact ⟨hPerimeter.ge.trans hLengths.1,
      (congrArg (fun m : ℕ => (m : ℝ)) hEuler).ge.trans hLengths.2⟩

/-- The original observed intrinsic fibres use their actual finite core,
physical boundary catalogue and exact old WP normalization. -/
theorem actualIntrinsicFibre_proved {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u, v} P) (H : HyperbolicCurveGeometry.{u, v, w} G)
    (A : HuangCarrierGeometry G H) (B : SourceBundle A.ambient A.complete_domain)
    (W : ClassicalWPSource B) (D : ClassicalBorderedWPSource W A.bordered) :
    actualIntrinsicFibreTarget G H A B W D := by
  obtain ⟨C, hC, hInput⟩ := native_intrinsic_filling_inputs W D.slices A.bordered D.native
  apply actualIntrinsicFibreTarget_of_pointwise G H A B W D C hC
  · intro h a k hs _ x hx X T hT
    exact (hInput h a k hs x hx X).1 T hT
  · intro h a k hs _ x hx X
    exact (hInput h a k hs x hx X).2

end WP.V5.Spectral.ActualTraceReview
