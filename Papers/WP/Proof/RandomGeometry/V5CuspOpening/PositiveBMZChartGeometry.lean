import Papers.WP.Proof.RandomGeometry.V5BCNative.OpeningBMZDevelopedHolonomy
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.ActualWPMixture
import Papers.WP.Proof.RandomGeometry.V5CuspOpening.IntrinsicCapScreen
import Papers.WP.Proof.Local.BorderedSource.SliceSource

/-! Independently published positive BMZ Glue and its measured
coordinates on the actual original labelled WP space. The comparison
with the old decoded surface is proved separately. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical

universe u v w

namespace WP.V5.CuspOpening

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Representation WP.V5.Local.CoreMarking WP.V5.Local.BorderedWP
open WP.V5.Brownian.BC WP.V5.Brownian.BC.Common WP.V5.Brownian.BC.Geometry
open OpeningHead SideDevelopment WP.V5.DenseGeometry WP.V5.DenseCapCount

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ}
  {hs : WP.Stable 0 (N+2)} {V : ClassicalWPTypeSource B 0 (N+2) hs}
  (S : ClassicalBorderedTypeSource V) {L : ℝ} (hL : 0 < L)

/-- The full independently published positive BMZ inverse chart on the
literal labelled angular/simplex cells. The degree-one clause records
only the positive Glue holonomy in the theorem's own quadrilateral
development, with the genuine physical rib pairings of Lemma 12.
No zero-length realization, old cutoff or comparison with the v5
opening construction is included in this classical input. -/
structure ClassicalPositiveBMZChart where
  decode : PositiveOpeningCode N → G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)
  measurable_decode : Measurable decode
  wp_pushforward : Measure.map decode (positiveOpeningMeasure N L) =
    G.wpMeasure 0 (N+2) (oneBoundaryLengths (N+2) L)
  degree_one_development : ∀ᵐ x ∂labelledCellSum N,
    ∃ t : StrictFiniteTree 0, t.val = x.1 ∧
      ∃ D : Vertex (.inl t.val) → PSL2,
      (∀ (v w : Vertex (.inl t.val)) (j k : Fin 3), AdjacentSides (.inl t.val) v j w k →
        D w = D v * developingStep j k
          (bmzOpeningHalfShear (.inl t.val) v j + bmzOpeningHalfShear (.inl t.val) w k)) ∧
      ∃ η : BorderedWP.MarkedRepresentation V.referencePeripheral (oneBoundaryLengths (N+2) L),
        S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le)
          (toModuli η) = decode (openingCodeInsertion N x) ∧
        (markedImage η).val.group = Subgroup.closure (range (bmzDegreeOneDevelopedLeafPairing D hL))

variable {S hL}

/-- The original old WP sample and the degree-one positive chart now
determine one and the same actual marked positive holonomy image.
This identifies the whole effective deck group in its actual frame. -/
theorem actual_bmz_chart_group_ae_on_original_wp
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs V F)
    (BR : ClassicalPositiveBMZChart S hL) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∃ t : StrictFiniteTree 0, t.val = (D.encode X).1 ∧
        ∃ q : PSL2, ∃ η : BorderedWP.MarkedRepresentation V.referencePeripheral
          (oneBoundaryLengths (N+2) L),
          S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le)
            (toModuli η) = openActualWPCusp D BR.decode X ∧
          (markedImage η).val.group =
            (openingFoldSurfaceGroup (F.realize t).geometry.atlas (openingStrength L)
              (openingStrength_pos hL).le).val.group.map
              (MulAut.conj q).toMonoidHom := by
  unfold wpProbability
  apply Measure.ae_smul_measure
  have hMap := Measure.ae_smul_measure BR.degree_one_development (labelledChartConstant N)
  rw [←D.labelled_pushforward] at hMap
  filter_upwards [ae_of_ae_map D.measurable_encode.aemeasurable hMap] with X hGlue
  obtain ⟨t,ht,B,hB,η,hη,hGroup⟩ := hGlue
  refine ⟨t,ht,B (rootVertex _),η,hη,?_⟩
  rw [hGroup]
  exact bmz_degree_one_glued_holonomy_eq_actual_opening t (F.realize t) B hB hL

/-- The actual original labelled WP mixture (O.1) on both exact
measures. The only chart input is the independently published full
positive BMZ pushforward. -/
theorem actual_bmz_chart_probability_mixture (F : ClassicalFiniteGeometrySource)
    (D : ClassicalFiniteWPDictionary B N hs V F) (BR : ClassicalPositiveBMZChart S hL)
    (hN : 1 ≤ N) :
    let p := cuspVolume G 0 (N+2)/wpVolume G 0 (N+2) (oneBoundaryLengths (N+2) L)
    (∃ R : Measure (G.Moduli 0 (N+2) (oneBoundaryLengths (N+2) L)), IsProbabilityMeasure R ∧
      oneBoundaryWPProbability G (N+2) L =
        ENNReal.ofReal p • Measure.map (openActualWPCusp D BR.decode) (wpProbability G 0 (N+2)) +
          ENNReal.ofReal (1-p) • R) ∧
    0 ≤ 1-p ∧ 1-p ≤ L^2/16 :=
  actual_wp_opening_probability_mixture_quadratic D hN hL.le BR.decode BR.measurable_decode BR.wp_pushforward

/-- The actual positive WP rejection test, including the native energy,
support area and full frontier, tests exactly the constructed positive
fold on the same old WP sample. This identifies the surface used by
the deterministic opening cutoff without inserting a test equality. -/
theorem actual_bmz_chart_cutoff_ae_iff_opened_fold
    (F : ClassicalFiniteGeometrySource) (D : ClassicalFiniteWPDictionary B N hs V F)
    (BR : ClassicalPositiveBMZChart S hL) :
    ∀ᵐ X ∂wpProbability G 0 (N+2),
      ∀ ht : StrictAdmissible 0 (D.encode X).1.1 (D.encode X).1.2,
        let t : StrictFiniteTree 0 := ⟨(D.encode X).1,ht⟩
        let R := F.realize t
        ∀ a E : ℝ≥0∞,
          moduliHasOpeningCutoff a E
            ((S.toOriginal (oneBoundaryLengths (N+2) L) (oneBoundaryLengths_nonneg _ _ hL.le)).symm
              (openActualWPCusp D BR.decode X)) ↔
          HasActualCoreOpeningCutoff
            (openingFoldSurfaceGroup R.geometry.atlas (openingStrength L) (openingStrength_pos hL).le)
            a E := by
  filter_upwards [actual_bmz_chart_group_ae_on_original_wp F D BR] with X hMatch
  obtain ⟨t,ht,q,η,hη,hGroup⟩ := hMatch
  intro hDecoded
  let t₀ : StrictFiniteTree 0 := ⟨(D.encode X).1,hDecoded⟩
  have htEq : t = t₀ := Subtype.ext ht
  subst t
  dsimp only
  intro a E
  rw [←hη,MeasurableEquiv.symm_apply_apply,moduliHasOpeningCutoff_toModuli]
  exact (has_actual_core_opening_cutoff_conjugacy_iff _ _ q hGroup.symm a E).symm

end WP.V5.CuspOpening
