import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapAttachmentOriginal
import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningFixedCapLabelledCoordinate
import Mathlib.MeasureTheory.Measure.Prod

/-! The fixed-length child integral for the physical original Q.7
majorant with the exact exterior measure kept in the product. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP
open WP.V5.Spectral WP.V5.Spectral.PlanarCutoffs

universe u v w s
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc} {W : ClassicalWPSource SB}
  {M : HuangBorderedModuliFamily.{u,v,w} G}

/-- Use the same product-moment transport to recover the marked
cusp-first native core of a given child in the label-ordered slice. -/
theorem original_fixed_cap_labelled_product_moment_with_inverse_coordinates
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k+1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 → ∀ (σ : Equiv.Perm (Fin (k+1))),
      let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
      let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
      let ref := (W.typeData 0 (k+1) hs).referencePeripheral
      let μ := G.wpMeasure 0 (k+1) V
      let μ' := G.wpMeasure 0 (k+1) (V ∘ σ)
      ∃ e : G.Moduli 0 (k+1) V ≃ᵐ G.Moduli 0 (k+1) (V ∘ σ),
        MeasurePreserving e μ μ' ∧
        (∀ (Q : QuotientSurface.{0}) (ρ : MarkedRepresentation ref V),
          CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) →
          ∃ τ : MarkedRepresentation ref (V ∘ σ),
            ∃ _ : CoreCoordinateRealization Q (markedImage τ),
              (N.slices.typeSource 0 (k+1) hs).toOriginal _ (fun i => hV (σ i)) (toModuli τ) =
                e ((N.slices.typeSource 0 (k+1) hs).toOriginal _ hV (toModuli ρ))) ∧
        (∀ (Q : QuotientSurface.{0}) (τ : MarkedRepresentation ref (V ∘ σ)),
          CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage τ) →
          ∃ ρ : MarkedRepresentation ref V,
            ∃ _ : CoreCoordinateRealization Q (markedImage ρ),
              (N.slices.typeSource 0 (k+1) hs).toOriginal _ hV (toModuli ρ) =
                e.symm ((N.slices.typeSource 0 (k+1) hs).toOriginal _ (fun i => hV (σ i)) (toModuli τ))) ∧
        let F := nativeFixedCapAttachmentMajorant M k hs L hL d ∘ e.symm
        Measurable F ∧ ∀ {Z : Type s} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν],
          (∫⁻ p, F p.1 ∂μ'.prod ν) ≤ μ' univ * ν univ * ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_positive_cap_attachment_majorant_mean_le N U hCap
  refine ⟨C,hC,?_⟩
  intro k hk hs L hL d hLd hd σ
  dsimp only
  let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
  let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
  let μ := G.wpMeasure 0 (k+1) V
  let μ' := G.wpMeasure 0 (k+1) (V ∘ σ)
  let weight := nativeFixedCapAttachmentMajorant M k hs L hL d
  obtain ⟨hWeight,hMean⟩ := hBound k hk hs L hL d hLd hd
  obtain ⟨e,hMP,hCoordinates,hInverse⟩ :=
    exists_wp_boundary_relabelling_with_two_sided_native_child_coordinates W N.slices 0 (k+1) hs V hV σ
  let F := weight ∘ e.symm
  have hF : Measurable F := hWeight.comp e.symm.measurable
  refine ⟨e,hMP,hCoordinates,hInverse,hF,?_⟩
  intro Z mZ ν hν
  have hMeasure : μ' univ = μ univ := by
    have h := congrArg (fun m : Measure (G.Moduli 0 (k+1) (V ∘ σ)) => m univ) hMP.map_eq
    simpa only [Measure.map_apply e.measurable MeasurableSet.univ,preimage_univ] using h.symm
  have hIntegral : (∫⁻ Y, F Y ∂μ') = ∫⁻ X, weight X ∂μ := by
    rw [MeasurePreserving.lintegral_map_equiv F e hMP]
    exact lintegral_congr (fun X => congrArg weight (e.symm_apply_apply X))
  have hFin : μ univ ≠ ⊤ := G.finite_volume 0 (k+1) V hs hV
  have hPos : μ univ ≠ 0 := by
    intro hz
    have hv := fixed_cap_parent_volume_positive G k hs L hL.le
    change 0 < (μ univ).toReal at hv
    rw [hz,ENNReal.toReal_zero] at hv
    exact (lt_irrefl 0) hv
  have hUnnorm : (∫⁻ X, weight X ∂μ) ≤ μ univ * ENNReal.ofReal (C*d) := by
    change (∫⁻ X, weight X ∂(μ univ)⁻¹ • μ) ≤ _ at hMean
    rw [lintegral_smul_measure,smul_eq_mul] at hMean
    calc
      _ = μ univ * ((μ univ)⁻¹ * ∫⁻ X, weight X ∂μ) := by
        rw [←mul_assoc,ENNReal.mul_inv_cancel hPos hFin,one_mul]
      _ ≤ _ := mul_le_mul' le_rfl hMean
  have hProduct : Measurable (fun p : G.Moduli 0 (k+1) (V ∘ σ) × Z => F p.1) :=
    hF.comp measurable_fst
  change (∫⁻ p, F p.1 ∂μ'.prod ν) ≤ μ' univ * ν univ * ENNReal.ofReal (C*d)
  calc
    _ = ∫⁻ Y, ∫⁻ _ : Z, F Y ∂ν ∂μ' := lintegral_prod _ hProduct.aemeasurable
    _ = (∫⁻ X, weight X ∂μ) * ν univ := by
      simp only [lintegral_const,lintegral_mul_const _ hF,hIntegral]
    _ ≤ (μ univ * ENNReal.ofReal (C*d)) * ν univ := mul_le_mul' hUnnorm le_rfl
    _ = _ := by rw [hMeasure,mul_right_comm]

/-- The same relabelling of the positive-cuff WP child preserves the
physical core and transports the fixed-cuff expectation in the full
product with the exterior WP measure. -/
theorem original_fixed_cap_labelled_product_attachment_moment_le
    (N : ClassicalBorderedWPSource W M)
    (U : ∀ (a l : ℕ) (hs : Stable 0 (a+l+1)),
      ClassicalFixedPositivePlanarOrbitIntegration (a := a) (l := l) (N.slices.typeSource 0 (a+l+1) hs))
    (hCap : ClosedPlanarBoundaryCapping) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ), 2 ≤ k → ∀ (hs : Stable 0 (k+1))
      (L : ℝ) (hL : 0 < L) (d : ℝ), L ≤ d → d ≤ 1 → ∀ (σ : Equiv.Perm (Fin (k+1))),
      let V := carrierBoundaryLengths k (fun _ : Fin 1 => L)
      let hV := carrier_lengths_nonnegative k (fun _ : Fin 1 => L) (fun _ => hL)
      let ref := (W.typeData 0 (k+1) hs).referencePeripheral
      let μ := G.wpMeasure 0 (k+1) V
      let μ' := G.wpMeasure 0 (k+1) (V ∘ σ)
      ∃ e : G.Moduli 0 (k+1) V ≃ᵐ G.Moduli 0 (k+1) (V ∘ σ),
        MeasurePreserving e μ μ' ∧
        (∀ (Q : QuotientSurface.{0}) (ρ : MarkedRepresentation ref V),
          CoreCoordinateRealization (IntrinsicULift.liftSurface.{u} Q) (markedImage ρ) →
          ∃ τ : MarkedRepresentation ref (V ∘ σ),
            ∃ _ : CoreCoordinateRealization Q (markedImage τ),
              (N.slices.typeSource 0 (k+1) hs).toOriginal _ (fun i => hV (σ i)) (toModuli τ) =
                e ((N.slices.typeSource 0 (k+1) hs).toOriginal _ hV (toModuli ρ))) ∧
        let F := nativeFixedCapAttachmentMajorant M k hs L hL d ∘ e.symm
        Measurable F ∧ ∀ {Z : Type s} [MeasurableSpace Z] (ν : Measure Z) [IsFiniteMeasure ν],
          (∫⁻ p, F p.1 ∂μ'.prod ν) ≤ μ' univ * ν univ * ENNReal.ofReal (C*d) := by
  obtain ⟨C,hC,hBound⟩ := original_fixed_cap_labelled_product_moment_with_inverse_coordinates N U hCap
  refine ⟨C,hC,?_⟩
  intro k hk hs L hL d hLd hd σ
  obtain ⟨e,hMeasure,hCoordinates,_,hMoment⟩ := hBound k hk hs L hL d hLd hd σ
  exact ⟨e,hMeasure,hCoordinates,hMoment⟩

end WP.V5.Stage1.PruningAttachment
