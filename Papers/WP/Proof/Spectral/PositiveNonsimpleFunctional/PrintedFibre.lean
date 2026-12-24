import Papers.WP.Proof.Spectral.PositiveNonsimpleFunctional.Complete

/-! The printed signed planar fibre at every positive length on the literal
auxiliary orbifold moduli space with its fixed-length WP measure. -/

noncomputable section
set_option autoImplicit false
universe u v w

namespace WP.V5.Stage1.NonsimpleFunctional

open Set MeasureTheory WP WP.External WP.V5.Spectral WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.BorderedWP
open scoped _root_.Classical

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B0 : SourceBundle A hc}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  (M : HuangBorderedModuliFamily.{u,v,w} G)

theorem original_rawFibre_native_chart (a k : ℕ) (hs : Stable 0 (a+k))
    (L : Fin k → ℝ) (hL : ∀ i, 0 < L i) (f : ℝ → ℝ) (T : ℝ) :
    let x := carrierBoundaryLengths a L
    let hx := carrier_lengths_nonnegative a L hL
    let S := D.typeSource 0 (a+k) hs
    rawFibre M a k hs L f T =
      ∫ Y, huangFillingOrbital (M.realize 0 a k hs L hL (S.toOriginal x hx Y)) f T
        ∂S.family.measure x hx := by
  intro x hx S
  rw [rawFibre, dite_eq_left hL]
  exact ((S.measure_preserving x hx).integral_comp (S.toOriginal x hx).measurableEmbedding
    (fun Y => huangFillingOrbital (M.realize 0 a k hs L hL Y) f T)).symm

/-- Every fixed positive labelled fibre has the same Borel unnormalized
signed integral and intrinsic original statistic, including all filling
repetitions. The normalized ratio and the cap-series normalization are
two explicit operations on the same measure. -/
theorem original_positive_planar_fibre (N : NativeBorderedFamilySource D M)
    (a k : ℕ) (hs : Stable 0 (a+k)) (hk : 1 ≤ k)
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Measurable (fun L => rawFibre M a k hs L f T) ∧
    Measurable (fun L => normalizedFibre M a k hs L f T) ∧
    ∀ (L : Fin k → ℝ) (hL : ∀ i, 0 < L i),
      let x := carrierBoundaryLengths a L
      let hx := carrier_lengths_nonnegative a L hL
      let S := D.typeSource 0 (a+k) hs
      let F := fun Y => huangFillingOrbital (M.realize 0 a k hs L hL (S.toOriginal x hx Y)) f T
      Integrable F (S.family.measure x hx) ∧
      rawFibre M a k hs L f T = (∫ Y, F Y ∂S.family.measure x hx) ∧
      rawFibre M a k hs L f T = wpVolume G 0 (a+k) x * huangCarrierFibre G M 0 a k hs L f T ∧
      normalizedFibre M a k hs L f T =
        (2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3)) * (∫ Y, F Y ∂S.family.measure x hx) := by
  have hr := Classical.intrinsic_fibre_source W0 D M N
  refine ⟨rawFibre_measurable M hr a k hs hk f T B hf,
    normalizedFibre_measurable M hr a k hs hk f T B hf, ?_⟩
  intro L hL x hx S F
  have hInt := ((hr.choose_spec.2 0 a k hs hk f T B hf).2 L hL).1
  have hEq := original_rawFibre_native_chart W0 D M a k hs L hL f T
  refine ⟨?_,hEq,rawFibre_eq_volume_mul_average M a k hs L f T,?_⟩
  · exact ((S.measure_preserving x hx).integrable_comp_emb (S.toOriginal x hx).measurableEmbedding).mpr hInt
  · simpa only [normalizedFibre] using congrArg (fun z : ℝ => (2*Real.pi^2)^(-((a : ℤ)+(k : ℤ)-3)) * z) hEq

end WP.V5.Stage1.NonsimpleFunctional
