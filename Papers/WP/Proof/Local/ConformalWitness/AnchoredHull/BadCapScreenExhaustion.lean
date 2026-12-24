import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.BadCapRootedWaist
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicFrickeRootCount
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SourceFrameCap

/-! A nested exhaustion of the actual intrinsic screens counts each
fixed-area physical bad cap containing the root, including infinitely
many overlapping caps. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
open Set MeasureTheory Filter
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.AnchoredHull

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.WordGraphBorel
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.ConformalWitness.BadCapMultiplicity
open WP.V5.Stage1 WP.V5.Stage1.LiteralCutTransplant
open WP.External.HyperbolicPacking

/-- Fixed-type domination by the exact intrinsic screen counts. The
remaining coverage input concerns the actual Fricke exhaustion of each
single finite-area side. No counting or area comparison is supplied
through that input. -/
theorem actual_fixed_area_bad_caps_le_intrinsic_screen_sup_of_eventually
    (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (lΔ : SL2Lift (Deck Δ))
    (E : DeckIsometry) (hE : IsometricDeckConjugacy Γ Δ E)
    (x : ℍ) (hRoot : E x = UpperHalfPlane.I) (h : ℝ) (j : ℕ)
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    (σ : ℕ → Set (TotalModuli S Z)) (d t B : ℕ → ℝ)
    (hCover : ∀ b : NativeAxialPrimitive Δ, hasSimpleWaistTrace Δ b.val →
      UpperHalfPlane.I ∉ translatedAxis Δ b.val →
      waistOpenSideArea Δ b.val UpperHalfPlane.I = ENNReal.ofReal (localFiniteCapArea j) →
      pslWaistLength b.val ≤ h * localFiniteCapArea j →
      ∀ᶠ i : ℕ in atTop, intrinsicRootFrickeWaist S Z (σ i) (j+2) (d i) (h * localFiniteCapArea j)
        (t i) (B i) Δ b.val) :
    (({K ∈ nativePSLBadGeodesicCaps Γ l h | projection Γ x ∈ interior K ∧
        area Γ K = ENNReal.ofReal (localFiniteCapArea j)}.encard : ℕ∞) : ℝ≥0∞) ≤
      ⨆ i, (intrinsicRootFrickeWaistCount S Z (σ i) (j+2) (d i)
        (h * localFiniteCapArea j) (t i) (B i) Δ : ℝ≥0∞) := by
  classical
  let Q : Set (Set (OrbitSurface Γ)) := {K ∈ nativePSLBadGeodesicCaps Γ l h |
    projection Γ x ∈ interior K ∧ area Γ K = ENNReal.ofReal (localFiniteCapArea j)}
  let L := h * localFiniteCapArea j
  let N (i : ℕ) := intrinsicRootFrickeWaistCount S Z (σ i) (j+2) (d i) L (t i) (B i) Δ
  change (Q.encard : ℝ≥0∞) ≤ ⨆ i, (N i : ℝ≥0∞)
  have hQ : Q.encard ≤ ⨆ i, (N i : ℕ∞) := by
    apply ENat.forall_natCast_le_iff_le.mp
    intro m hm
    obtain ⟨T,hT,hCard⟩ := Set.exists_subset_encard_eq hm
    have hFin : T.Finite := Set.encard_lt_top_iff.mp (hCard ▸ ENat.natCast_lt_top _)
    let : Finite T := hFin.to_subtype
    have hNat : Nat.card T = m := by
      rw [Nat.card_coe_set_eq]
      exact_mod_cast hFin.cast_ncard_eq.trans hCard
    let e : Fin m ≃ T := (Finite.equivFinOfCardEq hNat).symm
    let K (i : Fin m) : Set (OrbitSurface Γ) := (e i).val
    have hK (i : Fin m) : K i ∈ Q := hT (e i).property
    have hKI : Function.Injective K := Subtype.val_injective.comp e.injective
    have hs (i : Fin m) := actual_native_bad_cap_interior_has_waist Γ l h (K i)
      (hK i).1 x (hK i).2.1
    choose a hSimple hOff hClose hArea hFinite hLength using hs
    have hDistinct := pairwise_cuspConjugate_not_of_distinct_rooted_caps Γ l K hKI a x hClose
    let p (i : Fin m) : WaistSideRoot := ⟨((Γ,(a i).val),x),
      (a i).property.1.1,(a i).property.2,hOff i⟩
    let q (i : Fin m) := isometricWaistSideRoot (p i) Δ E hE
    let A (i : Fin m) : Deck Γ := ⟨(a i).val,(a i).property.1.1⟩
    let b (i : Fin m) : NativeAxialPrimitive Δ := ⟨(q i).val.1.2,
      (primitive_isometricDeckEquiv_iff hE (A i)).mpr (a i).property.1,(q i).property.2.1⟩
    have hHits (i : Fin m) : ∀ᶠ r : ℕ in atTop, intrinsicRootFrickeWaist S Z (σ r) (j+2) (d r) L
        (t r) (B r) Δ (b i).val := by
      have hS : hasSimpleWaistTrace Δ (b i).val :=
        (simple_isometricDeckEquiv_iff hE (A i) (a i).property.2).mpr (hSimple i)
      have hO : UpperHalfPlane.I ∉ translatedAxis Δ (b i).val :=
        hRoot ▸ (q i).property.2.2
      have hP := waistOpenSideArea_isometricWaistSideRoot (p i) Δ E hE l lΔ
      have hExact : waistOpenSideArea Δ (b i).val UpperHalfPlane.I =
          ENNReal.ofReal (localFiniteCapArea j) := by
        rw [← hRoot]
        exact hP.trans ((hArea i).trans (hK i).2.2)
      have hBaseLen : pslWaistLength (a i).val ≤ L := by
        have hi := hLength i
        rw [hArea i,(hK i).2.2,ENNReal.toReal_ofReal] at hi
        · exact hi
        · unfold localFiniteCapArea
          positivity
      exact hCover (b i) hS hO hExact
        ((pslWaistLength_isometricDeckEquiv hE (A i) (a i).property.2).trans_le hBaseLen)
    have hCommon : ∀ᶠ r : ℕ in atTop, ∀ i : Fin m,
        intrinsicRootFrickeWaist S Z (σ r) (j+2) (d r) L (t r) (B r) Δ (b i).val :=
      Filter.eventually_all.mpr hHits
    obtain ⟨r,hQual⟩ := hCommon.exists
    have hPair : Pairwise fun i i' => ¬ cuspConjugate Δ (b i).val (b i').val := by
      intro i i' hNe hConj
      exact hDistinct hNe ((cuspConjugate_isometricDeckEquiv_iff hE (A i) (A i')).mp hConj)
    have hN : m ≤ N r := (le_intrinsicRootFrickeWaistCount_iff S Z (σ r) (j+2)
      (d r) L (t r) (B r) Δ m).mpr ⟨fun i => (b i).val,hQual,hPair⟩
    exact le_iSup_of_le r (ENat.natCast_le_natCast.mpr hN)
  exact (ENat.toENNReal_mono hQ).trans_eq (by
    rw [ENat.toENNReal_iSup]
    simp only [ENat.toENNReal_coe])

/-- A nested family with a single screen hit for each cap gives the
same fixed-area count bound. -/
theorem actual_fixed_area_bad_caps_le_intrinsic_screen_sup
    (Γ Δ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group]
    [IsCancelSMul l.group ℍ] (lΔ : SL2Lift (Deck Δ))
    (E : DeckIsometry) (hE : IsometricDeckConjugacy Γ Δ E)
    (x : ℍ) (hRoot : E x = UpperHalfPlane.I) (h : ℝ) (j : ℕ)
    {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n) (Z : Set (Fin n))
    (σ : ℕ → Set (TotalModuli S Z)) (d t B : ℕ → ℝ)
    (hMono : ∀ b : PSL2, Monotone fun i =>
      intrinsicRootFrickeWaist S Z (σ i) (j+2) (d i) (h * localFiniteCapArea j)
        (t i) (B i) Δ b)
    (hCover : ∀ b : NativeAxialPrimitive Δ, hasSimpleWaistTrace Δ b.val →
      UpperHalfPlane.I ∉ translatedAxis Δ b.val →
      waistOpenSideArea Δ b.val UpperHalfPlane.I = ENNReal.ofReal (localFiniteCapArea j) →
      pslWaistLength b.val ≤ h * localFiniteCapArea j →
      ∃ i, intrinsicRootFrickeWaist S Z (σ i) (j+2) (d i) (h * localFiniteCapArea j)
        (t i) (B i) Δ b.val) :
    (({K ∈ nativePSLBadGeodesicCaps Γ l h | projection Γ x ∈ interior K ∧
        area Γ K = ENNReal.ofReal (localFiniteCapArea j)}.encard : ℕ∞) : ℝ≥0∞) ≤
      ⨆ i, (intrinsicRootFrickeWaistCount S Z (σ i) (j+2) (d i)
        (h * localFiniteCapArea j) (t i) (B i) Δ : ℝ≥0∞) := by
  apply actual_fixed_area_bad_caps_le_intrinsic_screen_sup_of_eventually Γ Δ l lΔ E hE
    x hRoot h j S Z σ d t B
  intro b hSimple hOff hArea hLength
  obtain ⟨r,hr⟩ := hCover b hSimple hOff hArea hLength
  exact (eventually_ge_atTop r).mono fun i hi => hMono b.val hi hr

/-- Sum the fixed-area counts over all original finite cap types. The
same closed subsets are counted before and after the area partition. -/
theorem actual_native_bad_cap_interior_count_le_sum_of_area_counts
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (h : ℝ) (q : OrbitSurface Γ)
    (hTypes : ∀ K ∈ nativePSLBadGeodesicCaps Γ l h, q ∈ interior K →
      ∃ j, area Γ K = ENNReal.ofReal (localFiniteCapArea j))
    (M : ℕ → ℝ≥0∞)
    (hFixed : ∀ j, (({K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K ∧
      area Γ K = ENNReal.ofReal (localFiniteCapArea j)}.encard : ℕ∞) : ℝ≥0∞) ≤ M j) :
    (({K ∈ nativePSLBadGeodesicCaps Γ l h | q ∈ interior K}.encard : ℕ∞) : ℝ≥0∞) ≤
      ∑' j, M j := by
  classical
  let Q : Set (Set (OrbitSurface Γ)) := {K ∈ nativePSLBadGeodesicCaps Γ l h |
    q ∈ interior K}
  let S (j : ℕ) : Set Q := {K | area Γ K.val = ENNReal.ofReal (localFiniteCapArea j)}
  let T (j : ℕ) : Set (Set (OrbitSurface Γ)) := {K ∈ nativePSLBadGeodesicCaps Γ l h |
    q ∈ interior K ∧ area Γ K = ENNReal.ofReal (localFiniteCapArea j)}
  have hTerm (j : ℕ) :
      (∑' K : Q, (S j).indicator (fun _ => (1 : ℝ≥0∞)) K) = ((T j).encard : ℝ≥0∞) := by
    let e : S j ≃ T j :=
      ⟨fun K => ⟨K.val.val,K.val.property.1,K.val.property.2,K.property⟩,
        fun K => ⟨⟨K.val,K.property.1,K.property.2.1⟩,K.property.2.2⟩,
        fun _ => rfl,fun _ => rfl⟩
    rw [← tsum_subtype (S j) (fun _ => (1 : ℝ≥0∞)), ← ENNReal.tsum_set_one (T j)]
    exact e.tsum_eq (fun _ => 1)
  change (Q.encard : ℝ≥0∞) ≤ ∑' j, M j
  rw [← ENNReal.tsum_set_one]
  calc
    _ ≤ ∑' K : Q, ∑' j, (S j).indicator (fun _ => (1 : ℝ≥0∞)) K := by
      apply ENNReal.tsum_le_tsum
      intro K
      obtain ⟨j,hj⟩ := hTypes K.val K.property.1 K.property.2
      have hjS : K ∈ S j := hj
      calc
        1 = (S j).indicator (fun _ => (1 : ℝ≥0∞)) K := (indicator_of_mem hjS (fun _ : Q => (1 : ℝ≥0∞))).symm
        _ ≤ _ := ENNReal.le_tsum (f := fun i : ℕ => (S i).indicator (fun _ => (1 : ℝ≥0∞)) K) j
    _ = ∑' j, ∑' K : Q, (S j).indicator (fun _ => (1 : ℝ≥0∞)) K := ENNReal.tsum_comm
    _ ≤ _ := ENNReal.tsum_le_tsum (fun j => (hTerm j).le.trans (hFixed j))

end WP.V5.Local.ConformalWitness.AnchoredHull
