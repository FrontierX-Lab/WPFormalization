import Papers.WP.Proof.Spectral.Cusps.ShortPantsAmbientTrialSpan
import Papers.WP.Proof.Spectral.Cusps.ShortPantsResidualProjection
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasNoncompact
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasCompleteness
import Papers.WP.Proof.V5.ShortCurves.Definitions
import Papers.WP.Proof.Spectral.RawLowSpace.RawSpace
import Papers.WP.Proof.Spectral.Cusps.ShortPantsActualSingleWaist
import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

/-! The original short-pants residual lower bound of Lemma 14.6,
on the actual pants components of a finite cut of the same surface. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true

open Set MeasureTheory Filter Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Spectral.ShortPantsResidual

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.Geometry.HyperbolicCusps WP.V5.Task2.CriticalMoving PartialSpectral
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.CoreDoubleSeam
open WP.V5.Stage1.RegularizedHeat WP.V5.DenseSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.RawLowSpace WP.V5.Spectral.ActualSmoothL2

open WP.V5.Task2.ShortCurves (residualLengthThreshold residualAnchorConstant)

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (hf : OrbitSurface.area Δ univ ≠ ⊤) (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))

/-- Lemma 14.6 for the actual cut family. The only spectral split supplied
is the ordinary orthogonal splitting within each actual eigenspace.
The residual count includes the multiplicities in the open interval. -/
theorem actual_short_pants_residual_count_ge
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
    (hShort : ∀ q ∈ F, Classes.length Δ q < 1 / 2)
    (c : Fin k → Classes.Primitive Δ)
    (hFront : ∀ i, frontier (ambientComponentImage Δ F (z i)) = Classes.trace Δ (c i))
    (hL : ∀ i, Classes.length Δ (c i) ≤ residualLengthThreshold e)
    (hB : ∀ i, (boundary (pieceGroup Δ F (z i)) (pieceDomain Δ F (z i))).Nonempty)
    (hχ : ∀ i, finiteCutBettiEuler Δ hf F hs hd (z i) (hz i) = -1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i)))
    (D : Cusps.CuspAtlas Δ) (j : Fin k → Fin D.count)
    (d : ∀ i, ParabolicCuspClass (pieceGroup Δ F (z i)))
    (hj : ∀ i, CuspAtlasCount.cuspClass Δ D (j i) = finiteCutCuspClassMap Δ F (z i) (hz i) (d i))
    (q : ∀ i, Classes.Primitive (pieceGroup Δ F (z i)))
    (hWaist : ∀ i, domainClassTrace (pieceGroup Δ F (z i)) (pieceDomain Δ F (z i)) (q i) =
      boundary (pieceGroup Δ F (z i)) (pieceDomain Δ F (z i)))
    (hQ : ∀ i, Classes.length (pieceGroup Δ F (z i)) (q i) = Classes.length Δ (c i))
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hSplit : ∀ lam ∈ Ioo (0 : ℝ) (1 / 4),
      eigenspace (ActualOperator.laplacian Δ hG) lam =
        Cusps.cuspidalEigenspace D hG lam ⊔ Cusps.residualEigenspace D hG lam) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ residualPantsCount Δ D hG e := by
  classical
  by_cases hk : 0 < k
  · let U (i : Fin k) := ambientComponentImage Δ F (z i)
    let C : ℝ := residualAnchorConstant
    let L := residualLengthThreshold e
    let η := 6 * L
    let t := 3 * e / 4
    have hC : 0 < C := by unfold C residualAnchorConstant; positivity
    have hS : 0 < 1 + C * e := by positivity
    have hL0 : 0 < L := by
      change 0 < e / (24 * (1 + C * e))
      positivity
    have hLsmall : L ≤ 1/48 := by
      change e / (24 * (1 + C * e)) ≤ 1/48
      refine (div_le_iff₀ (by positivity)).mpr ?_
      have hc := mul_nonneg hC.le he.le
      nlinarith [heq]
    have hSmall : 2 * (C * η + η / t) < 1 := by
      change 2 * (C * (6 * (e / (24 * (1 + C * e)))) +
        (6 * (e / (24 * (1 + C * e)))) / (3 * e / 4)) < 1
      have heq' : 2 * (C * (6 * (e / (24 * (1 + C * e)))) +
        (6 * (e / (24 * (1 + C * e)))) / (3 * e / 4)) =
          (C * e + 4 / 3) / (2 * (1 + C * e)) := by
        field_simp [he.ne',hS.ne']
        ring
      rw [heq',div_lt_iff₀ (by positivity)]
      nlinarith [mul_nonneg hC.le he.le]
    let : IsFiniteMeasure (ActualPDE.surfaceArea Δ) := ⟨lt_top_iff_ne_top.mpr hf⟩
    have hnc := Cusps.actual_noncompact_of_atlas_index Δ D (j ⟨0,hk⟩)
    choose f hLip hBd _hDefinition hZero hMass hE using fun i =>
      exists_actual_ambient_short_pants_distance_trial Δ hf F hs hd (z i) (hz i)
        (hχ i) (c i) (hFront i) ((hL i).trans hLsmall)
    have hRay (i : Fin k) : weakEnergy Δ (fun x => (f i x : ℂ)) ≤ ENNReal.ofReal η *
        ∫⁻ x, ENNReal.ofReal (f i x ^ 2) ∂OrbitSurface.area Δ := by
      apply (hE i).trans
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hL i) (by norm_num))) le_rfl
    have hOpen (i : Fin k) : IsOpen (U i) := ambientComponentImage_open Δ F (z i)
    obtain ⟨V,hVFin,hDim,hV,hTrials⟩ := exists_actual_short_pants_ambient_trial_span Δ hG
      U c hOpen hFront hDisj η (by positivity) f hLip hBd hZero hMass hRay
    let : FiniteDimensional ℂ V := hVFin
    refine (by exact_mod_cast hDim : ((k - 1 : ℕ) : ℝ≥0∞) ≤
      (Module.finrank ℂ V : ℝ≥0∞)).trans ?_
    refine actual_residual_count_ge_trial_finrank Δ D hG hnc hSplit e t η C
      (by dsimp [t]; positivity) (by dsimp [t]; linarith) heq (by positivity) hC.le hSmall
      (⋃ i, U i) (MeasurableSet.iUnion (fun i => (hOpen i).measurableSet)) V hV hTrials ?_
    intro p hp hpCus hpFin
    have hpBig : p ∈ windowPlusConstant Δ hG t :=
      (show actualWindowSpace Δ hG t ≤ windowPlusConstant Δ hG t from le_sup_left) hp
    obtain ⟨w,hw⟩ := windowPlusConstant_le_source_range Δ hG t hpBig
    change w.property.2.toLp w.val = p at hw
    subst p
    have hMass := actual_original_disjoint_short_pants_cuspidal_mass_le Δ hf F hs hd z hz
      hShort hB hχ hDisj D j d hj q hWaist
      (fun i => (hQ i).trans_le ((hL i).trans hLsmall)) hG
      w.val w.property hpCus hpFin
    refine le_trans ?_ hMass
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae w.property.2.coeFn_toLp] with x hx
    rw [hx]
  · have hk' : k = 0 := Nat.eq_zero_of_not_pos hk
    simp [hk']

/-- Lemma 14.6 on the actual marked cut, with the original pants
topological type and original waist bound. The intrinsic waist and its
ambient readout are constructed from the physical boundary catalogue. -/
theorem actual_short_pants_residual_count_ge_of_type
    {k : ℕ} (z : Fin k → ℍ) (hz : ∀ i, z i ∈ cutOpen Δ F)
    (e : ℝ) (he : 0 < e) (heq : e < 1 / 4)
    (hShort : ∀ c ∈ F, Classes.length Δ c ≤ residualLengthThreshold e)
    (hType : ∀ i, let B := OriginalBD.borderedGeometry Δ F (z i) (hz i) hf hs hd
      B.genus = 0 ∧ B.cusps = 2 ∧ B.boundaries = 1)
    (hDisj : Pairwise (Disjoint on fun i => ambientComponentImage Δ F (z i)))
    (D : Cusps.CuspAtlas Δ)
    (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Δ))
    (hSplit : ∀ lam ∈ Ioo (0 : ℝ) (1 / 4),
      eigenspace (ActualOperator.laplacian Δ hG) lam =
        Cusps.cuspidalEigenspace D hG lam ⊔ Cusps.residualEigenspace D hG lam) :
    ((k - 1 : ℕ) : ℝ≥0∞) ≤ residualPantsCount Δ D hG e := by
  classical
  have hShort' (c : Classes.Primitive Δ) (hc : c ∈ F) : Classes.length Δ c < 1/2 := by
    refine (hShort c hc).trans_lt ?_
    unfold residualLengthThreshold residualAnchorConstant
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 4 * (1 + 8 * Real.pi) from by positivity) he.le]
  have hcusp (i : Fin k) : Nat.card (ParabolicCuspClass (pieceGroup Δ F (z i))) = 2 :=
    (hType i).2.1
  have hbound (i : Fin k) : Nat.card
      (ConnectedComponents (boundary (pieceGroup Δ F (z i)) (pieceDomain Δ F (z i)))) = 1 :=
    (hType i).2.2
  have hEuler (i : Fin k) : finiteCutBettiEuler Δ hf F hs hd (z i) (hz i) = -1 := by
    have h := OriginalBD.geometricGenus_euler Δ F (z i) (hz i) hf hs hd
    have hg : OriginalBD.geometricGenus Δ F (z i) (hz i) hf hs hd = 0 := (hType i).1
    rw [hg,hcusp,hbound] at h
    norm_num at h
    exact h
  choose c q hc hB hFront hWaist hLen using fun i =>
    actual_single_boundary_cut_waist Δ F hs hd (z i) (hz i) (hbound i)
  have hdExists (i : Fin k) : Nonempty (ParabolicCuspClass (pieceGroup Δ F (z i))) := by
    by_contra hn
    let : IsEmpty (ParabolicCuspClass (pieceGroup Δ F (z i))) := not_nonempty_iff.mp hn
    simpa using hcusp i
  let d (i : Fin k) := (hdExists i).some
  choose j hj using fun i => CuspAtlasCount.cuspClass_surjective Δ D
    (finiteCutCuspClassMap Δ F (z i) (hz i) (d i))
  exact actual_short_pants_residual_count_ge Δ hf F hs hd z hz e he heq hShort' c hFront
    (fun i => hShort (c i) (hc i)) hB hEuler hDisj D j d hj q hWaist hLen hG hSplit

end WP.V5.Spectral.ShortPantsResidual
