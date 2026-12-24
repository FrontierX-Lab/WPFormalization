import Papers.WP.Proof.Local.SourceWPOuterAssembly.CasesIntegral
import Papers.WP.Proof.Local.ActualRootIntegralRegularity.Joint
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst
import Papers.WP.Proof.Spectral.ActualWPHeatExpectation.FixedCutVolumePolynomial

/-! Absolute integrability of the genuine WP allocation kernels. The bound
uses only a compact physical length box and applies also for genus zero. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterAssembly
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.GenuineChildCut WP.V5.PatternKernel WP.V5.RecoveredSigned WP.V5.CutEdgeReindex
open WP.V5.SignedWP WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary WP.V5.Spectral
open WP.V5.BoundaryRelabelProposal.Actual WP.V5.SourceSlotRealization
open WP.V5.Stage1.RegularizedHeat.HeatExpectation

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0) (F : FibreFamily G)
  (hF : ∀ (g n : ℕ) (st : WP.Stable g n) (L : Fin n → ℝ) (hL : ∀ i, 0 ≤ L i)
    (R : ℝ) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j)
    (rho : MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f ((S.typeSource g n st).toOriginal L hL (toModuli rho)) =
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup (W0.typeData g n st).referencePeripheral L rho)
        R j (extendWindowTest f.val))

include hF in
/-- The original ordered cut kernel is integrable on each finite physical
box, with the actual root WP integral, all exterior volumes and the original
independent edge Jacobian. No lower bound on the parent genus is needed. -/
theorem actual_physical_kernel_integrable {n r : ℕ} (D : MulticurveCutData n r)
    (c : Fin D.components) (st : ∀ v, WP.Stable (D.genus v) (D.boundaryCount v))
    (W R : ℝ) (hW : 0 ≤ W) (hR : 0 ≤ R) (j : ℕ) (hj : 0 < j) (f : BorelWindowTest R j) :
    Integrable (fun x => actualPhysicalKernel F D c st x R hR j hj f) (orderedLengthMeasure r W) := by
  let m := Fintype.card (CarrierSide D c)
  let lab : Fin m ≃ CarrierSide D c := (Fintype.equivFin _).symm
  let y : PositiveLengths r → PositiveLengths m := fun x =>
    ⟨fun i => x.val (edgeOf D c lab i), fun i => x.property (edgeOf D c lab i)⟩
  let rootInt (x : PositiveLengths r) : ℝ := ∫ Y,
    F (D.genus c) (D.boundaryCount c) (st c) (D.boundaryLengths x.val c)
      (actual_boundary_lengths_nonneg D c x.val (fun i => (x.property i).le)) R hR j hj f Y
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)
  let vol (v : Fin D.components) (x : PositiveLengths r) :=
    wpVolume G (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v)
  have hvol (v : Fin D.components) : Measurable (vol v) := by
    have hmeas := ((actualBoundaryVolumePolynomial_continuous G (D.genus v) (D.boundaryCount v)).comp
      (cut_boundaryLengths_continuous D v)).measurable.comp
        (measurable_subtype_coe : Measurable (Subtype.val : PositiveLengths r → Fin r → ℝ))
    convert hmeas using 1
    funext x
    exact wpVolume_eq_actualBoundaryVolumePolynomial G _ _ (st v) _
      (actual_boundary_lengths_nonneg D v x.val (fun i => (x.property i).le))
  have hy : Measurable y := by
    apply Measurable.subtype_mk
    apply Measurable.of_eval
    intro i
    exact (measurable_pi_apply (edgeOf D c lab i)).comp measurable_subtype_coe
  have hcusp : WP.Stable (D.genus c) (cuspCount D c + m) := by
    have hb : cuspCount D c + m = D.boundaryCount c := by
      simpa only [Fintype.card_fin] using Fintype.card_congr (cuspFirstOrdering D c lab)
    simpa only [hb] using st c
  have hroot : Measurable rootInt := by
    have hn := (WP.V5.RootRegularity.measurable_sourceWPIntegral W0 S F hF
      (D.genus c) (cuspCount D c) m hcusp R hR j hj f).comp hy
    have he (x : PositiveLengths r) := actual_component_WP_integral_eq_source W0 S F hF D c lab (st c)
      hcusp x.val x.property R hR j hj f
    convert hn using 1
    funext x
    exact he x
  have hprod : Measurable (fun x : PositiveLengths r => ∏ v ∈ Finset.univ.erase c, vol v x) :=
    Finset.measurable_prod _ (fun v _ => hvol v)
  have hJ : Measurable (fun x : PositiveLengths r => ∏ i, x.val i) :=
    Finset.measurable_prod _ (fun i _ => (measurable_pi_apply i).comp measurable_subtype_coe)
  let mu := orderedLengthMeasure r W
  let _ : IsFiniteMeasure mu := by
    have he : MeasurableEmbedding (Subtype.val : PositiveLengths r → (Fin r → ℝ)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_positive_lengths r)
    refine ⟨?_⟩
    change orderedLengthMeasure r W univ < ⊤
    rw [orderedLengthMeasure, Measure.restrict_apply_univ, positiveLengthMeasure, he.comap_apply]
    have hs : Subtype.val '' physicalBox r W ⊆ Icc (fun _ : Fin r => (0 : ℝ)) (fun _ => W) := by
      rintro x ⟨z,hz,rfl⟩
      exact ⟨fun i => (z.property i).le,hz⟩
    exact lt_of_le_of_lt (measure_mono hs) isCompact_Icc.measure_lt_top
  have hBox : MeasurableSet (physicalBox r W) := by
    change MeasurableSet {x : PositiveLengths r | ∀ i, x.val i ≤ W}
    rw [ofPred_forall]
    exact MeasurableSet.iInter (fun i =>
      measurableSet_le ((measurable_pi_apply i).comp measurable_subtype_coe) measurable_const)
  obtain ⟨K,hK,hBound⟩ := f.property.2
  obtain ⟨M,hM⟩ := uniform_sameG_window_bound R hR
  obtain ⟨C,hC,hVolume⟩ :=
    WP.V5.Stage1.RegularizedHeat.HeatExpectation.fixed_cut_volume_compact_bound G D st W
  let B := (M:ℝ)^j*K*(2*Real.pi*(2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)) +
    (D.boundaryCount c:ℝ)*W*Real.sinh (R/2))
  have hB : 0 ≤ B := by
    dsimp [B]
    have hSinh : 0 ≤ Real.sinh (R/2) := Real.sinh_nonneg_iff.mpr (by positivity)
    positivity
  have hAE : ∀ᵐ x ∂mu, x ∈ physicalBox r W := ae_restrict_mem hBox
  change Integrable (fun x => rootInt x * (∏v ∈ Finset.univ.erase c, vol v x) * ∏i, x.val i) mu
  apply (integrable_const (B*C*W^r)).mono' ((hroot.mul hprod).mul hJ).aestronglyMeasurable
  filter_upwards [hAE] with x hx
  have hxB (i : Fin r) : x.val i ≤ W := hx i
  let L := D.boundaryLengths x.val c
  have hL (i : Fin (D.boundaryCount c)) : 0 ≤ L i :=
    actual_boundary_lengths_nonneg D c x.val (fun i => (x.property i).le) i
  have hLW (i : Fin (D.boundaryCount c)) : L i ≤ W := by
    dsimp [L, MulticurveCutData.boundaryLengths]
    cases (Fintype.equivFin (D.Boundary c)).symm i with
    | inl s => exact hW
    | inr e => exact hxB e.val.1
  have hsum : (∑i, L i) ≤ (D.boundaryCount c:ℝ)*W := by
    calc
      _ ≤ ∑_i : Fin (D.boundaryCount c), W := Finset.sum_le_sum (fun i _ => hLW i)
      _ = _ := by simp [nsmul_eq_mul]
  have hSinh : 0 ≤ Real.sinh (R/2) := Real.sinh_nonneg_iff.mpr (by positivity)
  have hbase : 2*Real.pi*(2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)-2) +
      (∑i, L i)*Real.sinh (R/2) ≤
      2*Real.pi*(2*(D.genus c:ℝ)+(D.boundaryCount c:ℝ)) +
      (D.boundaryCount c:ℝ)*W*Real.sinh (R/2) :=
    add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right hsum hSinh)
  have hpt (Y : G.Moduli (D.genus c) (D.boundaryCount c) L) :
      ‖F (D.genus c) (D.boundaryCount c) (st c) L hL R hR j hj f Y‖ ≤ B := by
    rw [Real.norm_eq_abs, family_value W0 S F hF]
    exact (hM P G H A hc SB (D.genus c) (D.boundaryCount c) (st c)
      (W0.typeData ..) (S.typeSource ..) L hL j f.val f.property.1 K hK hBound Y).trans
      (mul_le_mul_of_nonneg_left hbase (by positivity))
  let _ : IsFiniteMeasure (G.wpMeasure (D.genus c) (D.boundaryCount c) L) :=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st c) hL)⟩
  have hI : |rootInt x| ≤ B*vol c x := by
    simpa only [Real.norm_eq_abs, rootInt, vol, L, wpVolume, measureReal_def] using
      norm_integral_le_of_norm_le_const (μ := G.wpMeasure (D.genus c) (D.boundaryCount c) L)
        (Filter.Eventually.of_forall hpt)
  have hV : 0 ≤ ∏v ∈ Finset.univ.erase c, vol v x :=
    Finset.prod_nonneg (fun v _ => ENNReal.toReal_nonneg)
  have hJ0 : 0 ≤ ∏i, x.val i := Finset.prod_nonneg (fun i _ => (x.property i).le)
  have hJW : (∏i, x.val i) ≤ W^r := by
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      Finset.prod_le_prod₀ (s := Finset.univ) (fun i _ => (x.property i).le) (fun i _ => hxB i)
  have hvolEq : vol c x * (∏ v ∈ Finset.univ.erase c, vol v x) = D.volumeProduct G x.val := by
    simpa only [MulticurveCutData.volumeProduct,vol] using
      Finset.mul_prod_erase Finset.univ (fun v : Fin D.components => vol v x) (Finset.mem_univ c)
  have hvolB := hVolume x.val (fun i => ⟨(x.property i).le,hxB i⟩)
  change ‖rootInt x * (∏v ∈ Finset.univ.erase c, vol v x) * ∏i, x.val i‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hV, abs_of_nonneg hJ0]
  calc
    _ ≤ (B*vol c x)*(∏v ∈ Finset.univ.erase c, vol v x)*(∏i,x.val i) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hI hV) hJ0
    _ = B*D.volumeProduct G x.val*(∏i,x.val i) := by rw [mul_assoc B, hvolEq]
    _ ≤ B*C*(∏i,x.val i) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvolB hB) hJ0
    _ ≤ _ := mul_le_mul_of_nonneg_left hJW (mul_nonneg hB hC.le)

end WP.V5.OuterAssembly
