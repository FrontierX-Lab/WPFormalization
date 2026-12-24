import Papers.WP.Proof.Spectral.Huang.AmbientSource.ActualRetainedEigenspaceTrace
import Papers.WP.Proof.Spectral.Huang.Mean.ExceptionalTestQuotient

/-! Identify the original Borel cutoff diagonal with the actual indexed
positive subquarter eigenfunctions on the same retained surface. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w d

namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.DetectorProof WP.V5.Spectral.HuangContinuous
open WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.MultiplierProperties
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Wrappers WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open Set Filter MeasureTheory
open WP.V5.Spectral.FullMultiplicity WP.V5.AmbientMultiplicity
open WP.V5.Spectral.CriticalMeanProof (ExceptionalTest)
open WP.V5.Stage1.SupercriticalActualRates
open scoped UpperHalfPlane MatrixGroups ENNReal NNReal CStarAlgebra ComplexConjugate BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)
  (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))

local notation "Surface" => BorderedGeometry.surface (AmbientRealization.model A g n X)
local notation "Area" => QuotientSurface.area Surface
local notation "Γ" => SL2Lift.group (sourceLift W g n hs X)
local notation "NativeL2" => ActualPDE.L2Space Γ
local notation "U" => sourceNativeL2Equiv Surface (hc g n X) (sourceLift W g n hs X)

variable {δ : Type d} [MeasurableSpace δ] [MeasurableSingletonClass δ] [Countable δ]
  (modes : δ → SourceTraceEigenmode A B W g n hs X)
  (b : HuangBump) (hModes : ∀ j, (modes j).2.val ≠ 0)

local notation "Index" => δ ⊕ (Fin n × ℝ)
local notation "SpectralMeasure" => normalizedFullSpectralMeasure (δ := δ) n
local notation "Energy" => sourceTraceEnergy A B W g n hs X modes
variable (S : SpectralGeometry H) (RH : AmbientSpectralRealization A S)
  (hGraph : SourceGraphCertificates W)

local notation "Interval" => Icc (0 : ℝ) (huangMultiplierA b)

variable (J : ActualPDE.L2Space (sourceLift W g n hs X).group →ₗᵢ[ℂ]
    Lp ℂ 2 (normalizedFullSpectralMeasure (δ := δ) n))
  (ξ : Set.Icc (0 : ℝ) (huangMultiplierA b) → ℝ) (hξ : Measurable ξ) (D : ℝ≥0)
  (hD : ∀ x : Set.Icc (0 : ℝ) (huangMultiplierA b), |ξ x| ≤ D)

/-- The exact real weight of the original Borel multiplier at a
nonnegative physical energy. -/
def huangBorelWeightAtEnergy (e : ℝ) : ℝ :=
  if he : 0 ≤ e then
    let x₀ := laplaceValue (traceMovingMultiplier b) e
    let hx : x₀ ∈ Interval := by
      simpa only [trace_moving_multiplier_endpoint] using (laplaceValue_range
        (traceMovingMultiplier b) e he).1
    x₀ * ξ ⟨x₀,hx⟩
  else 0

include hD in
private theorem indexed_borel_product_bound (x : Interval) :
    |x.val * ξ x| ≤ ((Real.toNNReal (huangMultiplierA b) * D : ℝ≥0) : ℝ) := by
  have ha : 0 ≤ huangMultiplierA b := zero_le_one.trans (CriticalCountProof.bump_multiplier_gt_one b).le
  rw [abs_mul,abs_of_nonneg x.property.1,NNReal.coe_mul,Real.coe_toNNReal _ ha]
  exact mul_le_mul x.property.2 (hD x) (abs_nonneg _) ha

include hGraph hModes hξ in
/-- The constant-removed original Borel trace equals the sum of the
literal original RH eigenfunction masses on the same physical cutoff.
Every repeated positive subquarter index contributes its own mass. -/
theorem actual_huang_borel_indexed_exceptional_diagonal
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t : Index =>
          (((1 + Energy t)⁻¹ : ℝ) : ℂ) * (((J x : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t))
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    (hSupp : ∀ x : Interval, x.val ≤ 1 → ξ x = 0)
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let Y := truncationHeight L Q
    let hY := truncationHeight_ge_one L Q hL
    let χ := actualTruncationCutoff A B W g n hs X Y hY
    let ψ := fun x : Interval => x.val * ξ x
    let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J ψ
      (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
      (indexed_borel_product_bound b ξ D hD)
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    HasSum (fun i => inner ℂ (basis i) (χ (M (Z (χ (basis i))))))
      ((∑' j : SubquarterIndex S X, huangBorelWeightAtEnergy b ξ (indexEnergy S X j).val *
        ∫ p in truncation A B W g n hs X Y,
          Complex.normSq (RH.eigenfunction g n X j.val p) ∂Area : ℝ) : ℂ) := by
  dsimp only
  let Y := truncationHeight L Q
  let hY := truncationHeight_ge_one L Q hL
  let C := sourceTraceColumn A B W g n hs X modes E hE Y hY
  let f (t : Index) := if 0 < Energy t ∧ Energy t < 1/4 then
    huangBorelWeightAtEnergy b ξ (Energy t) * ‖C t‖^2 else 0
  obtain ⟨hInt,hMass⟩ := actual_retained_positive_spectral_mass_eq_indexed
    A B W g n hs X modes b hModes S RH hGraph J hn L hL Q E u hE hIdent hU hu
    hBruin hRcoeff hNative (huangBorelWeightAtEnergy b ξ) basis
  change Integrable f SpectralMeasure at hInt
  have hCont (j : Fin n) (r : ℝ) : f (Sum.inr (j,r)) = 0 := by
    have hnq : ¬ Energy (Sum.inr (j,r)) < 1/4 := by
      change ¬ ((1/4 : ℝ) + r^2 < 1/4)
      nlinarith [sq_nonneg r]
    exact ite_eq_right (fun h => hnq h.2)
  have hDisc : (∫ t, f t ∂SpectralMeasure) = ∑' j : δ, f (Sum.inl j) := by
    rw [integral_full_spectral_measure (n := n) f hInt]
    simp only [hCont,integral_zero,Finset.sum_const_zero,mul_zero,add_zero]
  have hTrace := actual_huang_borel_exceptional_diagonal
    A B W g n hs X modes b hModes J ξ hξ D hD hn L hL Q E u hE hIdent hU hu hBruin
    hRcoeff hNative hSupp basis
  dsimp only at hTrace
  convert hTrace using 1
  apply congrArg Complex.ofReal
  calc
    _ = ∫ t, f t ∂SpectralMeasure := hMass.symm
    _ = ∑' j : δ, f (Sum.inl j) := hDisc
    _ = _ := by
      apply tsum_congr
      intro j
      dsimp only [f]
      by_cases hj : 0 < Energy (Sum.inl j) ∧ Energy (Sum.inl j) < 1/4
      · have ha : Sum.inl j ∈ {t : Index | 0 < Energy t ∧ Energy t < 1/4} := hj
        rw [ite_eq_left hj, huangBorelWeightAtEnergy, dite_eq_left hj.1.le, indicator_of_mem ha]
        rfl
      · have ha : Sum.inl j ∉ {t : Index | 0 < Energy t ∧ Energy t < 1/4} := hj
        rw [ite_eq_right hj, indicator_of_notMem ha]

/-- On an actual positive subquarter energy, the smooth quotient
test recovers the original exceptional Fourier multiplier exactly. -/
theorem huangBorelWeightAtEnergy_testQuotient (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ)
    (ell : ℝ) (h0 : 0 ≤ ell) (h4 : ell < 1/4) :
    huangBorelWeightAtEnergy b (fun x => CriticalMeanProof.testQuotient ψ x.val) ell =
      ψ (CriticalMeanProof.exceptionalMultiplier b ell) := by
  have hScalar : laplaceValue (traceMovingMultiplier b) ell =
      CriticalMeanProof.exceptionalMultiplier b ell := by
    rw [laplaceValue,laplaceParameter_of_le ell h4.le,WP.V5.Spectral.ActualMovingTests.coordinate_fourier,
      Complex.ofReal_re,trace_moving_multiplier_coordinate]
  rw [huangBorelWeightAtEnergy,dite_eq_left h0]
  dsimp only
  rw [← hScalar]
  exact congrFun (CriticalMeanProof.testQuotient_cancel ψ hψ) _

/-- The exact indexed sum is the very smooth removed trace used in the
compact window majorant. The source counts all listed multiplicities. -/
theorem indexed_smooth_weighted_mass_eq_original_smooth_trace
    (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ) (L : ℝ) (Q : ℕ) :
    (∑' j : SubquarterIndex S X,
      huangBorelWeightAtEnergy b (fun p => CriticalMeanProof.testQuotient ψ p.val) (indexEnergy S X j).val *
        retainedMass A B W RH g n hs X L Q j.val) =
      smoothRemovedTrace A B W S RH g n hs X b L Q ψ := by
  let v (j : ℕ) := CriticalMeanProof.exceptionalTerm S b X ψ j *
    retainedMass A B W RH g n hs X L Q j
  have hSupport : Function.support v ⊆ {j : ℕ | ∃ ell : ℝ, S.positiveEigenvalue X j = some ell ∧ ell < 1/4} := by
    intro j hj
    by_contra h
    apply hj
    dsimp only [v]
    cases he : S.positiveEigenvalue X j with
    | none => simp only [CriticalMeanProof.exceptionalTerm,he,zero_mul]
    | some e =>
      have h4 : ¬ e < 1/4 := fun he4 => h ⟨e,he,he4⟩
      have hNot : ¬ (0 < e ∧ e < 1/4) := fun hp => h4 hp.2
      simp only [CriticalMeanProof.exceptionalTerm,he,ite_eq_right hNot,zero_mul]
  change _ = ∑' j : ℕ, v j
  rw [← tsum_subtype_eq_of_support_subset hSupport]
  apply tsum_congr
  intro j
  change _ =
    CriticalMeanProof.exceptionalTerm S b X ψ j.val * retainedMass A B W RH g n hs X L Q j.val
  have hPos := indexEnergy_positive S X j
  have h4 := (indexEnergy S X j).property.2
  rw [huangBorelWeightAtEnergy_testQuotient b ψ hψ _ hPos.le h4]
  have hsubquarter : 0 < (indexEnergy S X j).val ∧ (indexEnergy S X j).val < 1/4 := ⟨hPos,h4⟩
  simp only [CriticalMeanProof.exceptionalTerm,indexEnergy_spec S X j,ite_eq_left hsubquarter]

include hGraph hModes in
/-- For a smooth exceptional test, the original cutoff Borel diagonal is
precisely the smooth removed trace in the compact spectral majorant. -/
theorem actual_huang_borel_smooth_removed_diagonal
    (ψ : ℝ → ℝ) (hψ : ExceptionalTest ψ)
    (hn : 1 ≤ n) (L : ℝ) (hL : 0 ≤ L) (Q : ℕ)
    (E : SourceEisensteinSections A B W g n hs X)
    (u : δ → ActualPDE.Surface (sourceLift W g n hs X).group → ℂ)
    (hE : ∀ j r, Continuous (actualEisensteinOnSource A B W g n hs X E j r))
    (hIdent : EisensteinIdentification Γ ((W.typeData g n hs).sourceCusps X).atlas E)
    (hU : ∀ j, Measurable (u j))
    (hu : ∀ j, u j =ᵐ[ActualPDE.surfaceArea Γ] ((modes j).2.val : ActualPDE.Surface Γ → ℂ))
    (hBruin : NativeBruinHeightExpansion A B W g n hs X modes E u b 1)
    (hRcoeff : ∀ x : NativeL2,
      ((J (actualHuangNativeShiftedInverse A B W g n hs X hn x) : Lp ℂ 2 SpectralMeasure) : Index → ℂ)
        =ᵐ[SpectralMeasure] fun t : Index =>
          (((1 + Energy t)⁻¹ : ℝ) : ℂ) * (((J x : Lp ℂ 2 SpectralMeasure) : Index → ℂ) t))
    (hNative :
      let cut := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
      ∀ v : Lp ℂ 2 Area, ((J ((U).symm (cut v)) : Lp ℂ 2 SpectralMeasure) : Index → ℂ) =ᵐ[SpectralMeasure]
        fun t => ∫ y, ((U).symm (cut v)) y *
          conj (nativeBruinCoefficientMode A B W g n hs X E u t y) ∂(ActualPDE.surfaceArea Γ))
    {ι : Type*} [Countable ι] (basis : HilbertBasis ι ℂ (Lp ℂ 2 Area)) :
    let χ := actualTruncationCutoff A B W g n hs X (truncationHeight L Q) (truncationHeight_ge_one L Q hL)
    let c := sourceNormalizedConstant A g n X
    let Z : Lp ℂ 2 Area →L[ℂ] Lp ℂ 2 Area := 1 - InnerProductSpace.rankOne ℂ c c
    ∃ (D : ℝ≥0) (hD : ∀ x : Interval, |CriticalMeanProof.testQuotient ψ x.val| ≤ D),
      let ξ := fun x : Interval => CriticalMeanProof.testQuotient ψ x.val
      let hξ : Measurable ξ :=
        (CriticalMeanProof.testQuotient_exceptional ψ hψ).1.continuous.measurable.comp measurable_subtype_coe
      let M := actualHuangBorelQuotientMultiplier A B W g n hs X modes b hModes J
        (fun x => x.val * ξ x) (measurable_subtype_coe.mul hξ) (Real.toNNReal (huangMultiplierA b) * D)
        (indexed_borel_product_bound b ξ D hD)
      HasSum (fun i => inner ℂ (basis i) (χ (M (Z (χ (basis i))))))
        (smoothRemovedTrace A B W S RH g n hs X b L Q ψ : ℂ) := by
  let ξ := fun x : Interval => CriticalMeanProof.testQuotient ψ x.val
  have hCont := (CriticalMeanProof.testQuotient_exceptional ψ hψ).1.continuous
  obtain ⟨D,hBound⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ) (huangMultiplierA b))).bddAbove_image
    hCont.abs.continuousOn
  have hD (x : Interval) : |ξ x| ≤ (Real.toNNReal D : ℝ) :=
    (hBound ⟨x.val,x.property,rfl⟩).trans (Real.le_coe_toNNReal D)
  have hξ : Measurable ξ := hCont.measurable.comp measurable_subtype_coe
  have hSupp (x : Interval) (hx : x.val ≤ 1) : ξ x = 0 :=
    CriticalMeanProof.exceptionalTest_zero_below_one _ (CriticalMeanProof.testQuotient_exceptional ψ hψ) _ hx
  refine ⟨Real.toNNReal D,hD,?_⟩
  have h := actual_huang_borel_indexed_exceptional_diagonal A B W g n hs X modes b hModes S RH hGraph J
    ξ hξ (Real.toNNReal D) hD hn L hL Q E u hE hIdent hU hu hBruin hRcoeff hNative hSupp basis
  dsimp only at h
  change HasSum _ ((∑' j : SubquarterIndex S X, huangBorelWeightAtEnergy b ξ (indexEnergy S X j).val *
    retainedMass A B W RH g n hs X L Q j.val : ℝ) : ℂ) at h
  rw [indexed_smooth_weighted_mass_eq_original_smooth_trace A B W g n hs X b S RH ψ hψ L Q] at h
  exact h

end WP.V5.AmbientSpectral
