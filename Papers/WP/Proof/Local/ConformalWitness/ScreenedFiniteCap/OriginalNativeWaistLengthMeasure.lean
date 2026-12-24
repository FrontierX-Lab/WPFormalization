import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCapRootFullIntensity
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.OriginalCapWaistLebesgue
import Papers.WP.Proof.Local.ActualJointPrintedFamily.Family
import Papers.WP.Proof.Local.HyperbolicLawReconstruction.DensitySequence
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.OriginalBadCapAnchorAssembly
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! The length counting measure on actual unoriented fixed-type open caps
containing the root. The interval count uses the same primitive waists as
the original rooted screen exhaustion. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory Filter
open scoped Classical MatrixGroups ENNReal Topology UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint

private abbrev RootCapWaist (Γ : SurfaceGroup) (j : ℕ) :=
  {a : Deck Γ // 0 < pslWaistLength a.val ∧
    nativeOpenCapRootWaist (fun _ => True) j 0 (pslWaistLength a.val) Γ a.val}

private instance rootCapWaistSetoid (Γ : SurfaceGroup) (j : ℕ) : Setoid (RootCapWaist Γ j) where
  r a b := pslConjugateOrInverse a.val b.val
  iseqv := ⟨fun _ => ⟨1,Or.inl (by simp)⟩,
    fun h => WP.V5.ReindexedCut.pslConjugate_symm h,
    fun h h' => WP.V5.ReindexedCut.pslConjugate_trans h h'⟩

private abbrev RootCapWaistClass (Γ : SurfaceGroup) (j : ℕ) :=
  Quotient (rootCapWaistSetoid Γ j)

private instance (Γ : SurfaceGroup) (j : ℕ) : MeasurableSpace (RootCapWaistClass Γ j) := ⊤

private theorem psl_waist_length_conjugate (g a : PSL2) :
    pslWaistLength (g * a * g⁻¹) = pslWaistLength a := by
  unfold pslWaistLength
  congr 1
  ext r
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨g⁻¹ • z,?_⟩
    dsimp only
    simpa only [mul_smul,smul_inv_smul] using
      ((isometry_smul ℍ g).dist_eq (g⁻¹ • z) (a • (g⁻¹ • z))).symm
  · rintro ⟨z,rfl⟩
    refine ⟨g • z,?_⟩
    dsimp only
    simpa only [mul_smul,inv_smul_smul] using (isometry_smul ℍ g).dist_eq z (a • z)

private theorem psl_waist_length_inv (a : PSL2) : pslWaistLength a⁻¹ = pslWaistLength a := by
  unfold pslWaistLength
  congr 1
  ext r
  constructor
  · rintro ⟨z,rfl⟩
    refine ⟨a⁻¹ • z,?_⟩
    simp only [smul_inv_smul,dist_comm]
  · rintro ⟨z,rfl⟩
    refine ⟨a • z,?_⟩
    simp only [inv_smul_smul,dist_comm]

private theorem psl_waist_length_conjugateOrInverse {Γ : SurfaceGroup} {a b : Deck Γ}
    (h : pslConjugateOrInverse a b) : pslWaistLength a.val = pslWaistLength b.val := by
  obtain ⟨g,hg|hg⟩ := h
  · have he := congrArg (fun q : Deck Γ => q.val) hg
    change b.val = g.val * a.val * g.val⁻¹ at he
    rw [he,psl_waist_length_conjugate]
  · have he := congrArg (fun q : Deck Γ => q.val) hg
    change b.val = g.val * a.val⁻¹ * g.val⁻¹ at he
    rw [he,psl_waist_length_conjugate,psl_waist_length_inv]

private theorem rootCapWaist_rel_iff {Γ : SurfaceGroup} {j : ℕ} (a b : RootCapWaist Γ j) :
    (rootCapWaistSetoid Γ j).r a b ↔ cuspConjugate Γ a.val.val b.val.val := by
  constructor
  · rintro ⟨g,hg|hg⟩
    · exact ⟨g.val,g.property,Or.inl (congrArg Subtype.val hg)⟩
    · exact ⟨g.val,g.property,Or.inr (congrArg Subtype.val hg)⟩
  · rintro ⟨g,hg,h|h⟩
    · exact ⟨⟨g,hg⟩,Or.inl (Subtype.ext h)⟩
    · exact ⟨⟨g,hg⟩,Or.inr (Subtype.ext h)⟩

private def rootCapWaistLength (Γ : SurfaceGroup) (j : ℕ) : RootCapWaistClass Γ j → ℝ :=
  Quotient.lift (fun a => pslWaistLength a.val.val)
    (fun _ _ h => psl_waist_length_conjugateOrInverse h)

private theorem rootCapWaistLength_pos (Γ : SurfaceGroup) (j : ℕ) (a : RootCapWaistClass Γ j) :
    0 < rootCapWaistLength Γ j a := by
  induction a using Quotient.inductionOn with
  | _ b => exact b.property.1

private theorem measurable_rootCapWaistLength (Γ : SurfaceGroup) (j : ℕ) :
    Measurable (rootCapWaistLength Γ j) :=
  fun _ _ => trivial

/-- Each physical unoriented waist of a fixed type and positive length is
counted once. The root lies in its original open finite planar side. -/
def nativeRootedCapWaistLengthMeasure (Γ : SurfaceGroup) (j : ℕ) : Measure ℝ :=
  Measure.count.map (rootCapWaistLength Γ j)

private theorem finite_embedding_sup_eq_card (α : Type*) :
    (⨆ m : ℕ, if Nonempty (Fin m ↪ α) then (m : ℝ≥0∞) else 0) = (ENat.card α : ℝ≥0∞) := by
  classical
  rcases finite_or_infinite α with hFinite | hInfinite
  · let _ : Fintype α := Fintype.ofFinite α
    rw [ENat.card_eq_coe_fintype_card]
    change _ = (Fintype.card α : ℝ≥0∞)
    apply le_antisymm
    · apply iSup_le
      intro m
      split_ifs with h
      · obtain ⟨f⟩ := h
        have hm : m ≤ Fintype.card α := by
          simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f f.injective
        exact_mod_cast hm
      · exact zero_le
    · have h : Nonempty (Fin (Fintype.card α) ↪ α) := ⟨(Fintype.equivFin α).symm.toEmbedding⟩
      exact le_iSup_of_le (Fintype.card α) (by rw [ite_eq_left h])
  · let _ : Infinite α := hInfinite
    rw [ENat.card_eq_top_of_infinite]
    have h (m : ℕ) : Nonempty (Fin m ↪ α) := by
      obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq α m
      let f := (Fintype.equivFinOfCardEq (α := s) (by simpa using hs)).symm.toEmbedding
      exact ⟨f.trans (Function.Embedding.subtype _)⟩
    simp only [h,ite_true]
    change (⨆ m : ℕ, (m : ℝ≥0∞)) = ⊤
    exact ENNReal.iSup_natCast

private theorem rootCapWaist_pos_window {Γ : SurfaceGroup} {j : ℕ}
    (B : Set ℝ) {d L : ℝ} (a : PSL2)
    (h : nativeOpenCapRootWaist (fun p => pslWaistLength p.val.1.2 ∈ B) j d L Γ a) :
    ∃ b : RootCapWaist Γ j, b.val.val = a ∧ rootCapWaistLength Γ j (Quotient.mk' b) ∈ B ∩ Icc d L := by
  obtain ⟨p,hp,hPrim,hSimple,hSep,hLen,hC,hArea,hB⟩ := h
  have ha : p.val.1.2 = a := congrArg (fun q : (SurfaceGroup × PSL2) × ℍ => q.1.2) hp
  have hΓ : p.val.1.1 = Γ := congrArg (fun q : (SurfaceGroup × PSL2) × ℍ => q.1.1) hp
  have hm : a ∈ Γ.val.group := by
    have hm := p.property.1
    simpa only [ha,hΓ] using hm
  rw [ha] at hLen hB
  have hPos : 0 < pslWaistLength a := by
    obtain ⟨f,hf,l,hl,hTranslate⟩ := p.property.2.1
    rw [← ha,pslWaistLength_eq_period _ f hf l hl hTranslate]
    exact hl
  let b : RootCapWaist Γ j := ⟨⟨a,hm⟩, hPos,
    ⟨p,hp,hPrim,hSimple,hSep,⟨by simpa only [ha] using hPos.le,by simp only [ha,le_refl]⟩,
      hC,hArea,trivial⟩⟩
  exact ⟨b,rfl,hB,hLen⟩

private theorem rootCapWaist_mem_window {Γ : SurfaceGroup} {j : ℕ}
    (B : Set ℝ) {d L : ℝ} (b : RootCapWaist Γ j)
    (h : rootCapWaistLength Γ j (Quotient.mk' b) ∈ B ∩ Icc d L) :
    nativeOpenCapRootWaist (fun p => pslWaistLength p.val.1.2 ∈ B) j d L Γ b.val.val := by
  obtain ⟨p,hp,hPrim,hSimple,hSep,_,hC,hArea,_⟩ := b.property.2
  have ha : p.val.1.2 = b.val.val := congrArg (fun q : (SurfaceGroup × PSL2) × ℍ => q.1.2) hp
  change pslWaistLength b.val.val ∈ B ∩ Icc d L at h
  refine ⟨p,hp,hPrim,hSimple,hSep,ha.symm ▸ h.2,hC,hArea,?_⟩
  change pslWaistLength p.val.1.2 ∈ B
  simpa only [ha] using h.1

/-- The interval counts used in the exact original rooted screen law agree
with the physical unoriented waist counting measure. The same equivalence
holds when restricting to a further Borel set of lengths. -/
theorem nativeRootedCapWaistLengthMeasure_apply_window (Γ : SurfaceGroup) (j : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) (d L : ℝ) :
    nativeRootedCapWaistLengthMeasure Γ j (B ∩ Icc d L) =
      nativeOpenCapRootCount (fun p => pslWaistLength p.val.1.2 ∈ B) j d L Γ := by
  classical
  rw [nativeRootedCapWaistLengthMeasure,Measure.map_apply (measurable_rootCapWaistLength Γ j)
    (hB.inter measurableSet_Icc), Measure.count_apply
      ((hB.inter measurableSet_Icc).preimage (measurable_rootCapWaistLength Γ j))]
  change (ENat.card {a : RootCapWaistClass Γ j // rootCapWaistLength Γ j a ∈ B ∩ Icc d L} : ℝ≥0∞) = _
  rw [← finite_embedding_sup_eq_card]
  unfold nativeOpenCapRootCount
  congr 1
  funext m
  let Y := {a : RootCapWaistClass Γ j // rootCapWaistLength Γ j a ∈ B ∩ Icc d L}
  have he : Nonempty (Fin m ↪ Y) ↔
      ∃ a : Fin m → PSL2,
        (∀ i, nativeOpenCapRootWaist (fun p => pslWaistLength p.val.1.2 ∈ B) j d L Γ (a i)) ∧
        Pairwise fun i l => ¬cuspConjugate Γ (a i) (a l) := by
    constructor
    · rintro ⟨f⟩
      let b (i : Fin m) : RootCapWaist Γ j := (f i).val.out
      have hb (i : Fin m) : Quotient.mk' (b i) = (f i).val := (f i).val.out_eq'
      refine ⟨fun i => (b i).val.val,fun i => rootCapWaist_mem_window B (b i) ?_, ?_⟩
      · rw [hb]
        exact (f i).property
      · intro i l hil hC
        apply hil
        apply f.injective
        apply Subtype.ext
        rw [← hb i,← hb l]
        exact Quotient.sound ((rootCapWaist_rel_iff (b i) (b l)).mpr hC)
    · rintro ⟨a,ha,hPair⟩
      choose b hb hm using fun i => rootCapWaist_pos_window B (a i) (ha i)
      let f (i : Fin m) : Y := ⟨Quotient.mk' (b i),hm i⟩
      refine ⟨⟨f,?_⟩⟩
      intro i l hEq
      by_contra hne
      apply hPair hne
      rw [← hb i,← hb l]
      exact (rootCapWaist_rel_iff (b i) (b l)).mp (Quotient.exact (congrArg Subtype.val hEq))
  exact if_congr he rfl rfl


theorem nativeRootedCapWaistLengthMeasure_nonneg_only (Γ : SurfaceGroup) (j : ℕ)
    (B : Set ℝ) (hB : MeasurableSet B) :
    nativeRootedCapWaistLengthMeasure Γ j (B ∩ Ici 0) = nativeRootedCapWaistLengthMeasure Γ j B := by
  rw [nativeRootedCapWaistLengthMeasure,
    Measure.map_apply (measurable_rootCapWaistLength Γ j) (hB.inter measurableSet_Ici),
    Measure.map_apply (measurable_rootCapWaistLength Γ j) hB]
  congr 1
  ext a
  exact and_iff_left (rootCapWaistLength_pos Γ j a).le

private theorem nonnegative_length_windows_exhaust (B : Set ℝ) :
    (⋃ k : ℕ, B ∩ Icc 0 (k:ℝ)) = B ∩ Ici 0 := by
  ext x
  constructor
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    exact ⟨hk.1,hk.2.1⟩
  · intro hx
    obtain ⟨k,hk⟩ := exists_nat_ge x
    exact mem_iUnion.mpr ⟨k,hx.1,hx.2,hk⟩

/-- The whole physical waist counting measure varies measurably with the
original pointed hyperbolic quotient. No independent marked law is chosen. -/
theorem measurable_nativeRootedCapWaistLengthMeasure (j : ℕ) :
    Measurable (fun Γ : SurfaceGroup => nativeRootedCapWaistLengthMeasure Γ j) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let W (k : ℕ) := B ∩ Icc 0 (k:ℝ)
  have hW : Monotone W := fun _ _ h => inter_subset_inter_right B
    (Icc_subset_Icc le_rfl (Nat.cast_le.mpr h))
  have hs (Γ : SurfaceGroup) :
      nativeRootedCapWaistLengthMeasure Γ j B = ⨆ k, nativeRootedCapWaistLengthMeasure Γ j (W k) := by
    rw [← nativeRootedCapWaistLengthMeasure_nonneg_only Γ j B hB,
      ← nonnegative_length_windows_exhaust B]
    exact hW.measure_iUnion
  simp_rw [hs]
  apply Measurable.iSup
  intro k
  have hLength : Measurable (fun p : WaistSideRoot => pslWaistLength p.val.1.2) :=
    measurable_pslWaistLength.comp (measurable_snd.comp (measurable_fst.comp measurable_subtype_coe))
  simpa only [W,nativeRootedCapWaistLengthMeasure_apply_window _ j B hB _ _] using
    measurable_nativeOpenCapRootCount (fun p => pslWaistLength p.val.1.2 ∈ B)
      (hB.preimage hLength) j 0 (k:ℝ)


open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.Local.Statements
open WP.V5.Local.ConformalWitness.BadCapMultiplicity WP.V5.Local.ParabolicMean
open WP.V5.Local.ConformalWitness.FiniteCuspCap
open WP.V5.RawFibre WP.Topology.StandardOrientable

/-- The per-area waist intensity from the limiting physical area-rooted
surface, after removing the known area weight of each cap of this type. -/
def nativeCapWaistIntensity (η : Measure SurfaceGroup) (j : ℕ) : Measure ℝ :=
  (ENNReal.ofReal (localFiniteCapArea j))⁻¹ •
    η.bind (fun Γ => nativeRootedCapWaistLengthMeasure Γ j)

private theorem nativeCapWaistIntensity_apply_nonnegative_prefix
    (η : Measure SurfaceGroup) (j : ℕ) (L : ℝ) :
    nativeCapWaistIntensity η j (Iic L) =
      (ENNReal.ofReal (localFiniteCapArea j))⁻¹ *
        ∫⁻ Γ, nativeOpenCapRootCount (fun _ => True) j 0 L Γ ∂η := by
  have hInt : Iic L ∩ Ici 0 = Icc 0 L := by
    ext x
    exact and_comm
  rw [nativeCapWaistIntensity, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply measurableSet_Iic (measurable_nativeRootedCapWaistLengthMeasure j).aemeasurable]
  congr 1
  apply lintegral_congr
  intro Γ
  rw [← nativeRootedCapWaistLengthMeasure_nonneg_only Γ j (Iic L) measurableSet_Iic, hInt]
  simpa only [univ_inter,mem_univ] using
    nativeRootedCapWaistLengthMeasure_apply_window Γ j univ MeasurableSet.univ 0 L

private theorem nativeCapWaistIntensity_negative_prefix
    (η : Measure SurfaceGroup) (j : ℕ) {L : ℝ} (hL : L < 0) :
    nativeCapWaistIntensity η j (Iic L) = 0 := by
  rw [nativeCapWaistIntensity, Measure.smul_apply, smul_eq_mul,
    Measure.bind_apply measurableSet_Iic (measurable_nativeRootedCapWaistLengthMeasure j).aemeasurable]
  have hEmpty : Iic L ∩ Ici 0 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
    (fun x hx => (hL.trans_le hx.2).not_ge hx.1)
  simp_rw [← nativeRootedCapWaistLengthMeasure_nonneg_only _ j (Iic L) measurableSet_Iic, hEmpty]
  simp only [measure_empty,lintegral_zero,mul_zero]

private theorem cap_density_apply_prefix (f : ℝ → ℝ≥0∞) (L : ℝ) :
    ((volume.restrict (Ioi 0)).withDensity f) (Iic L) = ∫⁻ l in Ioc 0 L, f l := by
  rw [withDensity_apply f measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
  have hInt : Iic L ∩ Ioi 0 = Ioc 0 L := by
    ext x
    exact and_comm
  rw [hInt]

private theorem original_cap_density_prefix_finite {P : WP.PsiTheory}
    (G : WeilPeterssonGeometry P) (lam : ℝ) (hlam : 0 ≤ lam) (j : ℕ) (L : ℝ) :
    (∫⁻ l in Ioc 0 L, ENNReal.ofReal (localCapWaistDensity P G lam j l)) ≠ ∞ := by
  have hCompact : IsCompact (localCapWaistDensity P G lam j '' Icc 0 (max L 0)) :=
    isCompact_Icc.image_of_continuousOn
      ((local_cap_waist_density_continuousOn P G lam hlam j).mono Icc_subset_Ici_self)
  obtain ⟨M,hM⟩ := hCompact.bddAbove
  have hBound :
      (∫⁻ l in Ioc 0 L, ENNReal.ofReal (localCapWaistDensity P G lam j l)) ≤
        ∫⁻ _l in Ioc 0 L, ENNReal.ofReal M := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with l hl
    exact ENNReal.ofReal_le_ofReal (hM ⟨l,⟨hl.1.le,hl.2.trans (le_max_left L 0)⟩,rfl⟩)
  apply ne_of_lt (lt_of_le_of_lt hBound ?_)
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Ioc_lt_top

universe v w z

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) (j : ℕ) (hCap : WP.Stable 0 (j+3))

local notation "Marks" =>
  TotalModuli (ClassicalWPTypeSource.referencePeripheral (W.typeData 0 (j+3) hCap)) (oneWaistFace (j+2))

include S in
/-- Equation (X.2) as an equality of measures for every original fixed
cap type. The random counting measure is on the actual limiting surface,
using the same intrinsic planar side and unoriented waist as the screens. -/
theorem actual_x2_native_cap_intensity_eq_density
    [T2Space Marks] [LocallyCompactSpace Marks]
    (C : QuotientClassicalGeometry) (η : Measure SurfaceGroup) [IsProbabilityMeasure η]
    (lam : ℝ) (hlam : 0 < lam) (hA : AnnealedAt SB C lam (unframedQuotientLaw C η))
    (hGeo : ∀ᵐ Γ ∂η, area Γ univ = ⊤ ∧ ∀ (K : Set (OrbitSurface Γ)), IsCompact K →
      ∀ (B : Set K) (g m : ℕ), Nonempty (PairModel K B g m) → g = 0)
    (gs ns : ℕ → ℕ) (hs : ∀ i, WP.Stable (gs i) (ns i))
    (hpos : ∀ i, G.wpMeasure (gs i) (ns i) (fun _ => 0) univ ≠ 0)
    (hg : Tendsto gs atTop atTop)
    (hDensity : Tendsto (fun i => cuspDensity (gs i) (ns i)) atTop (𝓝 lam)) :
    nativeCapWaistIntensity η j =
      (volume.restrict (Ioi 0)).withDensity (fun L => ENNReal.ofReal (localCapWaistDensity P G lam j L)) := by
  let f (L : ℝ) := ENNReal.ofReal (localCapWaistDensity P G lam j L)
  let ν : Measure ℝ := (volume.restrict (Ioi 0)).withDensity f
  let μ := nativeCapWaistIntensity η j
  have hPrefix (L : ℝ) : μ (Iic L) = ν (Iic L) := by
    rw [cap_density_apply_prefix]
    by_cases hL : 0 ≤ L
    · rw [nativeCapWaistIntensity_apply_nonnegative_prefix,
        actual_limit_native_cap_root_expectation_eq_area_times_intensity A hc W S j hCap C η
          lam hlam hA hGeo gs ns hs hpos hg hDensity L hL,
        original_one_waist_lintegral_eq_scalar L f, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr
          (show 0 < localFiniteCapArea j by unfold localFiniteCapArea; positivity)).ne'
          ENNReal.ofReal_ne_top, one_mul]
    · rw [nativeCapWaistIntensity_negative_prefix η j (lt_of_not_ge hL),
        Ioc_eq_empty (by linarith), Measure.restrict_empty, lintegral_zero_measure]
  have hν (b : ℝ) : ν (Iic b) ≠ ∞ := by
    rw [cap_density_apply_prefix]
    exact original_cap_density_prefix_finite G lam hlam.le j b
  change μ = ν
  symm
  apply Measure.ext_of_Ioc' ν μ
  · intro a b _
    exact ne_of_lt (lt_of_le_of_lt (measure_mono (μ := ν) Ioc_subset_Iic_self)
      (lt_top_iff_ne_top.mpr (hν b)))
  · intro a b hab
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (hν a),
      measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic (by rw [hPrefix]; exact hν a),
      hPrefix a, hPrefix b]


open WP.V5.Local.HyperbolicLaw WP.V5.Local.InvariantLaw WP.V5.Stage1.NativeQuotient

/-- The same original annealed and quenched positive-density WP law
realizes the per-area intensity for every finite cusp count. Its
almost-sure planarity and infinite area follow from the proved limit law. -/
theorem exists_original_wp_irs_with_native_cap_waist_intensity
    {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
    {H : HyperbolicCurveGeometry.{0,v,w} G} (A : AmbientRealization H)
    (T : MulticurveTopology.{0,v,w,z} G H) (AC : AmbientCurveCompatibility A T)
    (SB : SourceBundle A AC.complete_domain) (W0 : ClassicalWPSource SB)
    (MI : MirzakhaniIntegration G H T) (S : ClassicalBorderedSlices W0)
    (hTopology : WP.V5.Local.ConformalWitness.AnchoredHull.OneWaistFrickeTopology W0)
    (lam : ℝ) (hlam : 0 < lam) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧ IsSurfaceIRS η ∧
      AnnealedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      QuenchedAt SB quotientClassicalGeometry lam (unframedQuotientLaw quotientClassicalGeometry η) ∧
      ∀ j : ℕ, nativeCapWaistIntensity η j =
        (volume.restrict (Ioi 0)).withDensity (fun L => ENNReal.ofReal (localCapWaistDensity P G lam j L)) := by
  obtain ⟨_,_,η,hη⟩ := JointPrintedFamily.exists_same_actual_joint_full_printed_factorial_family
    A T AC SB W0 MI S quotientClassicalGeometry
  let p : {l : ℝ // 0 < l} := ⟨lam,hlam⟩
  obtain ⟨hProb,_,hIRS,_,hAnnealed,_,hQuenched,hGeo,_,_⟩ := hη p
  let _ := hProb
  obtain ⟨gs,ns,hs,hpos,hg,hDensity⟩ := exists_positive_wp_density_sequence P G lam hlam.le
  refine ⟨η p,hProb,hIRS,hAnnealed,hQuenched,?_⟩
  intro j
  have hCap : WP.Stable 0 (j+3) := by unfold WP.Stable; omega
  let CapMarks := TotalModuli (ClassicalWPTypeSource.referencePeripheral (W0.typeData 0 (j+3) hCap))
    (oneWaistFace (j+2))
  let : T2Space CapMarks := (hTopology j).1
  let : LocallyCompactSpace CapMarks := (hTopology j).2
  exact actual_x2_native_cap_intensity_eq_density A AC.complete_domain W0 S j hCap
    quotientClassicalGeometry (η p) lam hlam hAnnealed (hGeo.mono (fun Γ hΓ => ⟨hΓ.2,hΓ.1⟩))
    gs ns hs hpos hg hDensity

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
