import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningPhysicalMixture
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.OpeningDegreeOneDevelopment
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.SelectedCanonicalFibre

/-! Raw WP domination and actual physical cutoff on the same degree-one sample. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.DenseGeometry WP.V5.GenuineChildCut WP.V5.Brownian.BC.FiniteForestGeometry

/-- Recover raw domination from the normalized opening mixture when
the coefficient is the ratio of the two positive finite masses. -/
theorem opening_raw_domination_of_mixture {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (F : X → Y) (hF : Measurable F)
    (hμ : 0 < (μ univ).toReal) (hν : 0 < (ν univ).toReal)
    (R : Measure Y)
    (h : let p := (μ univ).toReal / (ν univ).toReal
      (ν univ)⁻¹ • ν = ENNReal.ofReal p • Measure.map F ((μ univ)⁻¹ • μ) +
        ENNReal.ofReal (1 - p) • R) :
    Measure.map F μ ≤ ν := by
  let m := μ univ
  let n := ν univ
  let p := m.toReal / n.toReal
  obtain ⟨hm₀,hm⟩ := ENNReal.toReal_pos_iff.mp hμ
  obtain ⟨hn₀,hn⟩ := ENNReal.toReal_pos_iff.mp hν
  have hp : ENNReal.ofReal p = m*n⁻¹ := by
    dsimp only [p]
    rw [ENNReal.ofReal_div_of_pos hν,ENNReal.ofReal_toReal hm.ne,ENNReal.ofReal_toReal hn.ne,
      div_eq_mul_inv]
  change n⁻¹ • ν = ENNReal.ofReal p • Measure.map F (m⁻¹ • μ) + ENNReal.ofReal (1 - p) • R at h
  have h₁ := congrArg (fun ρ : Measure Y => n • ρ) h
  rw [hp,Measure.map_smul _ hF.aemeasurable,smul_smul,ENNReal.mul_inv_cancel hn₀.ne' hn.ne,
    one_smul,smul_add,smul_smul,smul_smul] at h₁
  have h₂ : n * (m * n⁻¹) * m⁻¹ = 1 := by
    rw [show n * (m * n⁻¹) * m⁻¹ = (n*n⁻¹)*(m*m⁻¹) by ac_rfl,
      ENNReal.mul_inv_cancel hn₀.ne' hn.ne,ENNReal.mul_inv_cancel hm₀.ne' hm.ne,one_mul]
  rw [h₂,one_smul] at h₁
  intro U
  rw [h₁,Measure.add_apply]
  exact le_add_right le_rfl

open WP.V5.DenseCapCount WP.V5.Local.BorderedWP
open WP.V5.Local.Representation WP.V5.Local.FN

variable {Ψ : WP.PsiTheory} {G : WeilPeterssonGeometry Ψ}
  {H : HyperbolicCurveGeometry G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  {N : ℕ} {hs : WP.Stable 0 (N + 2)} {W : ClassicalWPTypeSource B 0 (N + 2) hs}
  (J : ClassicalBorderedTypeSource W) {L : ℝ} (hL : 0 < L)

set_option maxHeartbeats 1500000 in
-- The same normalized realization carries every representative of the given tree code.
/-- The actual positive moduli cutoff tests exactly the positive fold
of the original labelled sample. -/
theorem opening_cutoff_of_degree_one_geometry
    (f : FiniteTree × Equiv.Perm (Fin N) → G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L))
    (hg : ∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
      (f (actualFiniteWPLabelledShapeCode i y))) :
    let D := actualFiniteWPDictionary W
    ∀ᵐ X ∂wpProbability G 0 (N + 2),
      ∀ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
        let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
        let R := actualFiniteWPNormalizedGeometrySource.realize t
        ∀ a E : ℝ≥0∞,
          moduliHasOpeningCutoff a E
            ((J.toOriginal _ (oneBoundaryLengths_nonneg _ _ hL.le)).symm (f (D.encode X))) ↔
          HasActualCoreOpeningCutoff
            (openingFoldSurfaceGroup R.geometry.atlas (openingStrength L)
              (openingStrength_pos hL).le)
            a E := by
  intro D
  have hStrict : ∀ᵐ X ∂wpProbability G 0 (N + 2),
      ∃ i y, actualFiniteWPLabelledShapeCode (N := N) i y = D.encode X := by
    unfold wpProbability
    apply Measure.ae_smul_measure
    have h := Measure.ae_smul_measure (labelled_opening_strict_cells_ae N)
      (labelledChartConstant N)
    rw [← D.labelled_pushforward] at h
    exact ae_of_ae_map D.measurable_encode.aemeasurable h
  filter_upwards [hStrict] with X hX
  intro ht t R a E
  obtain ⟨i,y,hey⟩ := hX
  obtain ⟨η,hη,hRange,_⟩ := hg i y
  let s : StrictFiniteTree 0 := ⟨⟨i.1.val,y.val⟩,y.property⟩
  have he : s = t := Subtype.ext (congrArg Prod.fst hey)
  have he' := hη.trans (congrArg f hey)
  rw [←he',MeasurableEquiv.symm_apply_apply,moduliHasOpeningCutoff_toModuli]
  let Γ := openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le
  have hG : markedImage η = Γ := by
    apply Subtype.ext
    apply congrArg SubgroupState.mk
    apply ClosedSubgroup.toSubgroup_injective
    change η.val.hom.range =
      (openingFoldSurfaceGroup (actualFiniteWPNormalizedGeometrySource.realize t).geometry.atlas
        (openingStrength L) (openingStrength_pos hL).le).val.group
    rw [←he]
    exact hRange
  rw [hG]

set_option maxHeartbeats 1200000 in
-- The raw law and the physical cutoff statement are assembled for the same decoder.
/-- The exact labelled strict-cell law is dominated before normalizing
the WP measures, with the original physical moduli representatives. -/
theorem opening_physical_raw_degree_one (hN : 1 ≤ N) :
    ∃ f : FiniteTree × Equiv.Perm (Fin N) →
        G.Moduli 0 (N + 2) (oneBoundaryLengths (N + 2) L),
      Measurable f ∧ (∀ i y, PositiveDegreeOneOpeningGeometry J hL i y
        (f (actualFiniteWPLabelledShapeCode i y))) ∧
      labelledChartConstant N • Measure.map f (labelledCellSum N) ≤
        G.wpMeasure 0 (N + 2) (oneBoundaryLengths (N + 2) L) := by
  obtain ⟨f,hf,hF,hg,_,_,R,_,hLaw⟩ := opening_physical_positive_mixture J hL hN
  refine ⟨f,hf,hg,?_⟩
  rw [←actual_wp_degree_one_raw_law (actualFiniteWPDictionary W) f hf]
  have hOld := WP.V5.CoefficientsVolume.actual_cusp_volume_positive Ψ G 0 (N + 2) hs (by omega)
  exact opening_raw_domination_of_mixture _ _ _ hF hOld
    (hOld.trans_le (htsphere_boundary_volume_proved Ψ G _ (by omega) _
      (oneBoundaryLengths_nonneg _ _ hL.le)).1) R hLaw

end WP.V5.CuspOpening
