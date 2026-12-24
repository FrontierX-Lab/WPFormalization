import Papers.WP.Proof.Spectral.Huang.Sublinear.FixedCarrierLengthCount
import Papers.WP.Proof.Local.GlobalPairWindows.AllWindows

/-! Literal unlabelled carrier count at a bound on the sum of physical cut
lengths. Each catalogue root is counted once, independently of its ordering. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Stage1.CarrierCount

open Set WP.External WP.Critical
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Spectral
open WP.V5.CarrierRootedCut WP.V5.WindowRecords WP.V5.BoundedCodes
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.Stage1.GlobalPairWindows
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators Asymptotics
open MeasureTheory Filter

universe u v w

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance countDiscrete : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance countFree : IsCancelSMul l.group ℍ := source_lift_free B.surface l
variable {n : ℕ} (β : Fin n ≃ ParabolicCuspClass l.group) {L : ℝ}

private def fixedCatalogueDescriptor (F : ShortCatalogue B L) : MulticurveCutData n F.val.card :=
  cutData B hc l (nativeEdges B hc l F.val) (nativeEdges_injective B hc l F.val)
    (nativeEdges_simple B hc l F.val F.property.2.1)
    (nativeEdges_disjoint B hc l F.val F.property.2.2) β

private theorem fixedTypeRoots_card_over_catalogue (F : ShortCatalogue B L)
    {r : ℕ} (s : {s : Window B r L // windowCatalogue B s = F.val}) (h a k : ℕ) :
    (fixedTypeRoots (descriptor B hc l β s.val) h a k).card =
      (fixedTypeRoots (fixedCatalogueDescriptor B hc l β F) h a k).card := by
  let D := fixedCatalogueDescriptor B hc l β F
  let E := descriptor B hc l β s.val
  let κ := nativeEdges B hc l F.val
  let τ := nativeTuple B hc l s.val
  let hi := nativeEdges_injective B hc l F.val
  let hs := nativeEdges_simple B hc l F.val F.property.2.1
  let hd := nativeEdges_disjoint B hc l F.val F.property.2.2
  let ti := nativeTuple_injective B hc l s.val
  let ts := nativeTuple_simple B hc l s.val
  let td := nativeTuple_disjoint B hc l s.val
  let he := catalogue_window_cut_eq B hc l F s
  let e : Fin D.components ≃ Fin E.components := rootEquiv B hc l β κ hi hs hd τ ti ts td he
  have hRoots (c : Fin D.components) :
      c ∈ fixedTypeRoots D h a k ↔ e c ∈ fixedTypeRoots E h a k := by
    have hgen : E.genus (e c) = D.genus c :=
      genus_rootEquiv B hc l β κ hi hs hd τ ti ts td he c
    have hp := pieceAt_rootEquiv B hc l β κ hi hs hd τ ti ts td he c
    have hcusp : CutGraphData.cuspCount D c = CutGraphData.cuspCount E (e c) := by
      have hp' := congrArg (fun Q : IntrinsicPiece B => Q.model.cusps) hp
      simp only [pieceAt_cusps] at hp'
      exact hp'
    have hdegree : CutGraphData.degree D c = CutGraphData.degree E (e c) := by
      have hp' := congrArg (fun Q : IntrinsicPiece B => Q.model.boundaries) hp
      simp only [pieceAt_boundaries] at hp'
      exact hp'
    have hCover : (∀ i, ∃ b : Fin 2, D.edgeVertex (i,b) = c) ↔
        (∀ i, ∃ b : Fin 2, E.edgeVertex (i,b) = e c) := by
      have h := pair_edge_cover_rootEquiv B hc l β κ hi hs hd τ ti ts td he c c
      simp only [or_self] at h
      exact h
    rw [mem_fixedTypeRoots, mem_fixedTypeRoots, hgen, hcusp, hdegree, hCover]
  change (fixedTypeRoots E h a k).card = (fixedTypeRoots D h a k).card
  symm
  apply Finset.card_bij (fun c _ => e c)
  · exact fun c hc => (hRoots c).mp hc
  · exact fun _ _ _ _ heq => e.injective heq
  · intro c hc
    exact ⟨e.symm c, (hRoots _).mpr (by simpa using hc), by simp⟩

private theorem sum_windowCatalogue_length {r : ℕ} (s : Window B r L) :
    (∑ e, B.curves.length (s.val e)) =
      ∑ c ∈ windowCatalogue B s, B.curves.length c := by
  unfold windowCatalogue
  rw [Finset.sum_image (fun i _ j _ he => s.property.1 he)]

private def catalogueLengthCountWeight (h a k : ℕ) (F : ShortCatalogue B L) : ℝ≥0∞ :=
  if (∑ c ∈ F.val, B.curves.length c) ≤ L then
    ((fixedTypeRoots (fixedCatalogueDescriptor B hc l β F) h a k).card : ℝ≥0∞)
  else 0

private def windowLengthCountWeight (h a k : ℕ) (s : AllWindows B L) : ℝ≥0∞ :=
  if (∑ e, B.curves.length (s.2.val e)) ≤ L then
    ((fixedTypeRoots (descriptor B hc l β s.2) h a k).card : ℝ≥0∞)
  else 0

private theorem windowLengthCountWeight_eq_catalogue (h a k : ℕ) (F : ShortCatalogue B L)
    (s : CatalogueFibre B L F) :
    windowLengthCountWeight B hc l β h a k s.val =
      catalogueLengthCountWeight B hc l β h a k F := by
  have hcat : windowCatalogue B s.val.2 = F.val := congrArg Subtype.val s.property
  unfold windowLengthCountWeight catalogueLengthCountWeight
  rw [sum_windowCatalogue_length B s.val.2, hcat,
    fixedTypeRoots_card_over_catalogue B hc l β F ⟨s.val.2, hcat⟩ h a k]

private theorem weighted_windowLengthCount_eq_catalogue (h a k : ℕ) (v : ℕ → ℝ≥0∞) :
    (∑'r : ℕ, v r * ∑'s : Window B r L, windowLengthCountWeight B hc l β h a k ⟨r,s⟩) =
      ∑'F : ShortCatalogue B L, (F.val.card.factorial : ℝ≥0∞) *
        (v F.val.card * catalogueLengthCountWeight B hc l β h a k F) := by
  calc
    _ = ∑'s : AllWindows B L, v s.1 * windowLengthCountWeight B hc l β h a k s := by
      simp_rw [← ENNReal.tsum_mul_left]
      exact (ENNReal.tsum_sigma' (fun s : AllWindows B L =>
        v s.1 * windowLengthCountWeight B hc l β h a k s)).symm
    _ = ∑'F : ShortCatalogue B L, ∑'s : CatalogueFibre B L F,
        v s.val.1 * windowLengthCountWeight B hc l β h a k s.val := by
      refine (ENNReal.tsum_fiberwise (fun s : AllWindows B L =>
        v s.1 * windowLengthCountWeight B hc l β h a k s)
        (windowCatalogueOf B L)).symm.trans ?_
      apply tsum_congr
      intro F
      let e : ↥(windowCatalogueOf B L ⁻¹' {F}) ≃ CatalogueFibre B L F :=
        { toFun := fun s => ⟨s.val, by
            simpa only [Set.mem_preimage, Set.mem_singleton_iff] using s.property⟩
          invFun := fun s => ⟨s.val, by
            simpa only [Set.mem_preimage, Set.mem_singleton_iff] using s.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact e.tsum_eq (fun s : CatalogueFibre B L F =>
        v s.val.1 * windowLengthCountWeight B hc l β h a k s.val)
    _ = _ := by
      apply tsum_congr
      intro F
      let e := (catalogueFibreSigmaEquiv B L F).trans (sigmaCatalogueFibreEquiv B L F)
      let : Finite (CatalogueFibre B L F) := Finite.of_equiv (WindowsOverCatalogue B F) e.symm
      let : Fintype (CatalogueFibre B L F) := Fintype.ofFinite _
      calc
        _ = ∑'_s : CatalogueFibre B L F, v F.val.card *
            catalogueLengthCountWeight B hc l β h a k F := by
          apply tsum_congr
          intro s
          have hr : s.val.1 = F.val.card := (windowCatalogue_card B s.val.2).symm.trans
            (congrArg Finset.card (congrArg Subtype.val s.property))
          exact congrArg₂ (· * ·) (congrArg v hr)
            (windowLengthCountWeight_eq_catalogue B hc l β h a k F s)
        _ = _ := by
          rw [tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
            ← Nat.card_eq_fintype_card, all_window_catalogue_fibre_card B L F]

section OriginalSource

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB)

/-- Literal count indexed by the physical short cut catalogues and their
native fixed-type roots. There is no order on a contributing catalogue. -/
def originalFixedTypeCatalogueCount {g n : ℕ} (hg : WP.Stable g n) (h a k : ℕ) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let beta := Classical.choose (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg)
  ∑' F : ShortCatalogue B L,
    if F.val.card ∈ Finset.Icc 1 k then
      catalogueLengthCountWeight B (hcA g n X) l (beta X) h a k F
    else 0

/-- The inverse factorial exactly cancels the labellings of each actual
physical catalogue, including distinct roots of the same cut and loop sides. -/
theorem original_fixed_type_length_count_eq_unordered {g n : ℕ} (hg : WP.Stable g n)
    (h a k : ℕ) (L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    originalFixedTypeLengthCount A hcA W0 hg h a k L X =
      originalFixedTypeCatalogueCount A hcA W0 hg h a k L X := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let beta := Classical.choose
    (WP.V5.SourceCuspLabels.exists_actual_source_cusp_labels A hcA W0 g n hg) X
  let v (r : ℕ) : ℝ≥0∞ := if r ∈ Finset.Icc 1 k then (r.factorial : ℝ≥0∞)⁻¹ else 0
  change (∑ r ∈ Finset.Icc 1 k, (r.factorial : ℝ≥0∞)⁻¹ *
    ∑'s : Window B r L, windowLengthCountWeight B (hcA g n X) l beta h a k ⟨r,s⟩) = _
  calc
    _ = ∑' r : ℕ, v r * ∑'s : Window B r L,
        windowLengthCountWeight B (hcA g n X) l beta h a k ⟨r,s⟩ := by
      rw [tsum_eq_sum (s := Finset.Icc 1 k)]
      · apply Finset.sum_congr rfl
        intro r hr
        simp only [v, ite_eq_left hr]
      · intro r hr
        simp only [v, ite_eq_right hr, zero_mul]
    _ = _ := by
      rw [weighted_windowLengthCount_eq_catalogue]
      unfold originalFixedTypeCatalogueCount
      apply tsum_congr
      intro F
      by_cases hF : F.val.card ∈ Finset.Icc 1 k
      · simp only [v, ite_eq_left hF]
        rw [← mul_assoc, ENNReal.mul_inv_cancel
          (by exact_mod_cast Nat.factorial_ne_zero F.val.card) (ENNReal.natCast_ne_top _), one_mul]
      · simp only [v, ite_eq_right hF, zero_mul, mul_zero]


variable (T : MulticurveTopology G H) (S0 : ClassicalBorderedSlices W0)

include T S0 in
theorem original_fixed_type_catalogue_count_measurable {g n : ℕ} (hg : WP.Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0)) (h a k : ℕ) (L : ℝ) :
    Measurable (originalFixedTypeCatalogueCount A hcA W0 hg h a k L) := by
  have he := funext (original_fixed_type_length_count_eq_unordered A hcA W0 hg h a k L)
  rw [←he]
  exact original_fixed_type_length_count_measurable A T hcA W0 S0 hg h11 h20 h a k L

include T S0 in
/-- Equation (S.12) for the original unordered physical carrier count. -/
theorem sublinear_original_fixed_type_catalogue_count_isLittleO
    {ι : Type*} {l : Filter ι} (g n : ι → ℕ)
    (hg : Filter.Tendsto g l Filter.atTop) (hn : Filter.Tendsto n l Filter.atTop)
    (hd : Filter.Tendsto (fun i => (n i : ℝ) / (g i : ℝ)) l (nhds 0))
    (hst : ∀ i, WP.Stable (g i) (n i))
    {h a k : ℕ} (hs : WP.Stable h (a + k)) (hm : 2 ≤ carrierComplexity h a k)
    (L : ℝ) (hL : 0 ≤ L) :
    (∀ᶠ i in l, (∫⁻ X, originalFixedTypeCatalogueCount A hcA W0 (hst i) h a k L X
      ∂wpProbability G (g i) (n i)) ≠ ∞) ∧
    ((fun i => (∫⁻ X, originalFixedTypeCatalogueCount A hcA W0 (hst i) h a k L X
      ∂wpProbability G (g i) (n i)).toReal) =o[l]
        (fun i => (n i : ℝ) ^ 2 / (g i : ℝ))) := by
  simpa only [original_fixed_type_length_count_eq_unordered] using
    sublinear_original_fixed_type_length_count_isLittleO A T hcA W0 S0 g n hg hn hd hst hs hm L hL

end OriginalSource
end WP.V5.Stage1.CarrierCount
