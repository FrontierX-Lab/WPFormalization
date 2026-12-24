import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalScreenedCapIntensityExhaustion

/-! Removing the lower physical waist cutoff of the original rooted
fixed-type expectation. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set MeasureTheory Filter
open scoped MatrixGroups ENNReal Topology
universe v w

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.Joint WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.RawFibre
open WP.V5.Local.SurfaceRooting WP.V5.Local.AreaRootedBalls WP.V5.Local.Statements
open WP.V5.Local.ParabolicMean WP.V5.Local.InvariantLaw WP.V5.Local.FN WP.V5.MeasuredGeometry
open WP.V5.OuterAssembly WP.V5.CutEdgeReindex WP.V5.RootRegularity WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.Topology.StandardOrientable

open scoped Classical in
private theorem native_open_cap_root_count_antitone_lower
    (ok : WaistSideRoot → Prop) (j : ℕ) (L : ℝ) (Γ : SurfaceGroup) :
    Antitone (fun d : ℝ => nativeOpenCapRootCount ok j d L Γ) := by
  intro d d' hd
  unfold nativeOpenCapRootCount
  refine iSup_mono fun m => ?_
  split_ifs with hA hB hB
  · exact le_rfl
  · exfalso
    obtain ⟨a, ha, hDistinct⟩ := hA
    refine hB ⟨a, fun i => ?_, hDistinct⟩
    obtain ⟨p, hp, hPrim, hSimple, hSep, hLen, hC, hArea, hAccept⟩ := ha i
    exact ⟨p, hp, hPrim, hSimple, hSep,⟨hd.trans hLen.1, hLen.2⟩, hC, hArea, hAccept⟩
  · exact zero_le
  · exact le_rfl

open scoped Classical in
private def capLowerCutoff (i : ℕ) : ℝ := 1 / ((i : ℝ) + 1)

open scoped Classical in
private theorem cap_lower_cutoff_pos (i : ℕ) : 0 < capLowerCutoff i := by
  unfold capLowerCutoff; positivity

open scoped Classical in
private theorem cap_lower_cutoff_antitone : Antitone capLowerCutoff := by
  intro i k hik
  apply one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ) + 1)
  have hk : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hik
  linarith only [hk]

open scoped Classical in
private theorem cap_lower_cutoff_tendsto : Tendsto capLowerCutoff atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

set_option maxHeartbeats 2300000 in
-- The finite witnessed counts must be reindexed at an eventual common cutoff.
open scoped Classical in
/-- Every finite collection counted at zero cutoff enters some positive
cutoff, on precisely the same original unoriented waists. -/
theorem native_open_cap_root_count_eq_sup_positive_cutoff
    (ok : WaistSideRoot → Prop) (j : ℕ) (L : ℝ) (Γ : SurfaceGroup) :
    nativeOpenCapRootCount ok j 0 L Γ =
      ⨆ i : ℕ, nativeOpenCapRootCount ok j (1 / ((i : ℝ) + 1)) L Γ := by
  apply le_antisymm
  · unfold nativeOpenCapRootCount
    apply iSup_le
    intro m
    split_ifs with hm
    · obtain ⟨a, ha, hDifferent⟩ := hm
      have hEach (q : Fin m) : ∀ᶠ i in atTop,
          nativeOpenCapRootWaist ok j (capLowerCutoff i) L Γ (a q) := by
        obtain ⟨p, hp, hPrim, hSimple, hSep, hLen, hC, hArea, hAccept⟩ := ha q
        have hLenPos : 0 < pslWaistLength p.val.1.2 := by
          obtain ⟨f, hf, l, hl, hTranslate⟩ := p.property.2.1
          rwa [pslWaistLength_eq_period _ f hf l hl hTranslate]
        filter_upwards [cap_lower_cutoff_tendsto.eventually_lt_const hLenPos] with i hi
        exact ⟨p, hp, hPrim, hSimple, hSep,⟨hi.le, hLen.2⟩, hC, hArea, hAccept⟩
      obtain ⟨i, hi⟩ := Filter.Eventually.exists (Filter.eventually_all.mpr hEach)
      apply le_iSup_of_le i
      apply le_iSup_of_le m
      rw [ite_eq_left ⟨a, hi, hDifferent⟩]
    · exact zero_le
  · exact iSup_le fun i =>
      native_open_cap_root_count_antitone_lower ok j L Γ (cap_lower_cutoff_pos i).le

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0, v} P}
  {H : HyperbolicCurveGeometry.{0, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j + 3))

local notation "R" => ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j + 3) hCap)
local notation "Marks" => TotalModuli R (oneWaistFace (j + 2))

set_option maxHeartbeats 2300000 in
-- The full rooted count tracks both the depth and compact Fricke exhaustions.
open scoped Classical in
/-- The same original open cap count is exhausted when the compact
Fricke screen, cusp depth and positive lower endpoint move together. -/
theorem native_open_cap_root_count_eq_sup_compact_positive_depth
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (hInfinite : area Γ univ = ⊤)
    (hPlan : ∀ (K : Set (OrbitSurface Γ)), IsCompact K → ∀ (B : Set K) (g m : ℕ),
      Nonempty (PairModel K B g m) → g = 0)
    (σ : ℕ → Set Marks) (hMono : Monotone σ) (hExhaust : (⋃ i, σ i) = univ)
    (L : ℝ) :
    nativeOpenCapRootCount (fun _ => True) j 0 L Γ =
      ⨆ i : ℕ, nativeOpenCapRootCount (fun p =>
        groupInIntrinsicFrickeScreen R (oneWaistFace (j + 2)) (σ i) (waistSideGroup p) ∧
        ¬waistSideDeepCusp p (i : ℝ)) j (1 / ((i : ℝ) + 1)) L Γ := by
  let A₀ (i : ℕ) (p : WaistSideRoot) := groupInIntrinsicFrickeScreen R (oneWaistFace (j + 2)) (σ i)
    (waistSideGroup p) ∧ ¬waistSideDeepCusp p (i : ℝ)
  change _ = ⨆ i, nativeOpenCapRootCount (A₀ i) j (capLowerCutoff i) L Γ
  apply le_antisymm
  · rw [native_open_cap_root_count_eq_sup_positive_cutoff]
    apply iSup_le
    intro k
    rw [native_cap_root_count_eq_sup_compact_fricke_depth W hCap Γ l hInfinite hPlan
      σ hMono hExhaust]
    apply iSup_le
    intro i
    apply le_iSup_of_le (max i k)
    refine (nativeOpenCapRootCount_mono (A := A₀ i) (B := A₀ (max i k)) (fun p h => ?_)
      j (capLowerCutoff k) L Γ).trans
      (native_open_cap_root_count_antitone_lower _ j L Γ
        (cap_lower_cutoff_antitone (le_max_right i k)))
    exact ⟨groupInIntrinsicFrickeScreen_mono R _ (hMono (le_max_left i k)) _ h.1,
      not_waistSideDeepCusp_mono (Nat.cast_le.mpr (le_max_left i k)) _ h.2⟩
  · apply iSup_le
    intro i
    refine (nativeOpenCapRootCount_mono (A := A₀ i) (B := fun _ => True)
      (fun _ _ => trivial) j (capLowerCutoff i) L Γ).trans ?_
    exact native_open_cap_root_count_antitone_lower _ j L Γ (cap_lower_cutoff_pos i).le


set_option maxHeartbeats 2300000 in
-- The rooted expectation uses the original joint area and cap intensity measures.
open scoped Classical in
include S in
/-- The unscreened original rooted expectation for the entire physical
waist interval, with the exact cap area factor in the first line of (X.3). -/
theorem actual_limit_native_cap_root_expectation_eq_area_times_intensity
    [T2Space Marks] [LocallyCompactSpace Marks]
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam))
    (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j 0 L Γ ∂η) =
      ENNReal.ofReal (localFiniteCapArea j) *
        ∫⁻ x : PositiveLengths 1, ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
          ∂orderedLengthMeasure 1 L := by
  let μ := orderedLengthMeasure 1 L
  let ρ (x : PositiveLengths 1) := ENNReal.ofReal (localCapWaistDensity P G lam j (x.val 0))
  let f (i : ℕ) (x : PositiveLengths 1) := if x.val 0 ∈ Icc (capLowerCutoff i) L then ρ x else 0
  let N (i : ℕ) := nativeOpenCapRootCount (fun _ => True) j (capLowerCutoff i) L
  have hN (i : ℕ) : Measurable (N i) :=
    measurable_nativeOpenCapRootCount _ (by
        simp only [Set.ofPred_true]; exact MeasurableSet.univ) j _ L
  have hMon : Monotone N := fun i k hik Γ =>
    native_open_cap_root_count_antitone_lower _ j L Γ (cap_lower_cutoff_antitone hik)
  have hv : Continuous (fun x : PositiveLengths 1 => x.val 0) :=
    (continuous_apply 0).comp continuous_subtype_val
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp
    ((local_cap_waist_density_continuousOn P G lam hlam.le j).comp_continuous hv
      (fun x => (x.property 0).le)).measurable
  have hf (i : ℕ) : Measurable (f i) :=
    Measurable.ite (measurableSet_Icc.preimage hv.measurable) hρ measurable_const
  have hF : Monotone f := by
    intro i k hik x
    unfold f
    split_ifs with h₁ h₂ h₂
    · exact le_rfl
    · exact (h₂ ⟨(cap_lower_cutoff_antitone hik).trans h₁.1, h₁.2⟩).elim
    · exact zero_le
    · exact le_rfl
  have hSup : (∫⁻ x, ⨆ i, f i x ∂μ) = ∫⁻ x, ρ x ∂μ := by
    apply lintegral_congr_ae
    have hBox : ∀ᵐ x ∂μ, x ∈ physicalBox 1 L := ae_restrict_mem (measurableSet_physicalBox 1 L)
    filter_upwards [hBox] with x hx
    apply le_antisymm
    · exact iSup_le fun i => by unfold f; split_ifs <;> simp only [le_refl, zero_le]
    · obtain ⟨i, hi⟩ := (cap_lower_cutoff_tendsto.eventually_lt_const (x.property 0)).exists
      exact le_iSup_of_le i (by rw [show f i x = ρ x from ite_eq_left ⟨hi.le, hx 0⟩])
  calc
    _ = ∫⁻ Γ, ⨆ i, N i Γ ∂η :=
      lintegral_congr (native_open_cap_root_count_eq_sup_positive_cutoff _ j L)
    _ = ⨆ i, ∫⁻ Γ, N i Γ ∂η := lintegral_iSup hN hMon
    _ = ⨆ i, ENNReal.ofReal (localFiniteCapArea j) * (∫⁻ x, f i x ∂μ) := by
      congr 1
      funext i
      exact actual_limit_native_cap_expectation_eq_full_intensity A hc W S j hCap C η lam hlam
        hA hGeo gs ns hs hpos hg hDensity (capLowerCutoff i) L (cap_lower_cutoff_pos i) hL
    _ = _ := by rw [← ENNReal.mul_iSup, ← lintegral_iSup hf hF, hSup]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
