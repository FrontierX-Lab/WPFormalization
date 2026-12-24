import Papers.WP.Proof.Local.AnnularSecondMoment.MixedLeadingOrdering
import Papers.WP.Proof.Local.AnnularSecondMoment.MixedPhysicalPartition

/-! Reindex the original leading mixed physical pairs by their marked
ordered cuts with the exact inverse edge factorial. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 7000000

universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators

namespace WP.V5.Stage1.MixedCarrierWaist
open WP.External WP.External.HyperbolicPacking WP.External.ShortSupportingPieceGeometry
open WP.External.ShortFillingGeometry WP.Critical WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.SupportConjugation WP.V5.AnnularMean
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.CutSupport WP.V5.CarrierCut WP.V5.CarrierRootedCut WP.V5.BoundedCodes WP.V5.WindowRecords
open WP.V5.ActualSupportFunctor WP.V5.NativeRootBudget
open WP.V5.Stage1.ProfileAggregate WP.V5.Stage1.RootedProfile WP.V5.Stage1.CarrierCut
open WP.V5.Stage1.GlobalPairWindows WP.V5.Stage1.PhysicalPairCut WP.V5.Stage1.ActualBoundaryGraph
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group := source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := source_lift_free B.surface l

variable {n : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

private abbrev MixedPhysicalPairs (L : ℝ) :=
  CarrierImage B hc SP × {γ : B.curves.Primitive // γ ∈ actualSimpleFamily B L}

private def leadingPhysicalWeight (W R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (p : MixedPhysicalPairs B hc SP L) : ℝ≥0∞ :=
  if Disjoint (B.curves.trace p.2.val) p.1.val ∧
    p.2.val ∉ boundaryCatalogue B (normalizedPiece B hc l SP p.1) ∧
    isLeadingPhysicalExteriorPair B hc l beta SP W p.1 p.2.val then
      physicalCarrierFibre B hc h SP R j f p.1 * q (B.curves.length p.2.val) else 0

private def physicalUnionCatalogue {L : ℝ} (p : MixedPhysicalPairs B hc SP L) : Finset B.curves.Primitive :=
  insert p.2.val (boundaryCatalogue B (normalizedPiece B hc l SP p.1))

def leadingWindowRootWeight
    {r : ℕ} {W : ℝ} (σ : Window B r W) (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞)
    (p : Fin (descriptor B hc l beta σ).components × Fin r) : ℝ≥0∞ :=
  if MixedLeadingEligible (descriptor B hc l beta σ) (rootCap R j) p.1 p.2 ∧
    B.curves.length (σ.val p.2) ≤ L then
      actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l σ)
        (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
        (nativeTuple_disjoint B hc l σ) beta p.1) * q (B.curves.length (σ.val p.2)) else 0

/-- The weighted sum over genuine leading marked roots of one original
ordered cut, with the second root's own closed length window. -/
def leadingMixedWindowSum
    {r : ℕ} {W : ℝ} (σ : Window B r W) (R L : ℝ) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (q : ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ p, leadingWindowRootWeight B hc h l beta σ R L j f q p

/-- Every actual active marked leading cut term has a distinct physical
root pair with the exact same weights, and every such physical pair
represented in the cut occurs. -/
private theorem leading_mixed_window_eq_physical
    {r : ℕ} {W : ℝ} (σ : Window B r W) (R L : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    leadingMixedWindowSum B hc h l beta σ R L j f q =
      ∑' p : MixedPhysicalPairs B hc SP L,
        if windowCatalogue B σ = physicalUnionCatalogue B hc l SP p then
          leadingPhysicalWeight B hc h l beta SP W R L j f q p else 0 := by
  let C := Fin (descriptor B hc l beta σ).components × Fin r
  let P := MixedPhysicalPairs B hc SP L
  let u := leadingWindowRootWeight B hc h l beta σ R L j f q
  let v (p : P) := if windowCatalogue B σ = physicalUnionCatalogue B hc l SP p then
    leadingPhysicalWeight B hc h l beta SP W R L j f q p else 0
  let Rel (c : C) (p : P) := σ.val c.2 = p.2.val ∧
    p.1.val = (piece B hc l beta σ c.1).point '' intrinsicInterior (piece B hc l beta σ c.1).model
  have hFwd (c : Function.support u) : ∃ p : Function.support v, Rel c.val p.val ∧ u c.val = v p.val := by
    let a := c.val
    have hu : u a ≠ 0 := c.property
    have hGood : MixedLeadingEligible (descriptor B hc l beta σ) (rootCap R j) a.1 a.2 ∧
        B.curves.length (σ.val a.2) ≤ L := by
      by_contra hn
      exact hu (by simp only [u,leadingWindowRootWeight,hn,ite_false])
    have hAct : actualFibre R j f (actualComponentCoreGroup B hc h l (nativeTuple B hc l σ)
        (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ)
        (nativeTuple_disjoint B hc l σ) beta a.1) ≠ 0 := by
      intro hz
      apply hu
      unfold u leadingWindowRootWeight
      rw [ite_eq_left hGood,hz,zero_mul]
    obtain ⟨Y,hY,hSimple,hLen,hOut,hNew,hCat,hLead,hF⟩ :=
      active_leading_window_has_physical_pair B hc l beta SP h R L j f hf σ a.1 a.2
        hGood.1 hGood.2 hAct
    let p : P := (Y,⟨σ.val a.2,(mem_actualSimpleFamily B L _).mpr ⟨hLen,hSimple⟩⟩)
    have he : u a = v p := by
      have hs : Disjoint (B.curves.trace p.2.val) p.1.val ∧
          p.2.val ∉ boundaryCatalogue B (normalizedPiece B hc l SP p.1) ∧
          isLeadingPhysicalExteriorPair B hc l beta SP W p.1 p.2.val := ⟨hOut,hNew,hLead⟩
      have hh : windowCatalogue B σ = physicalUnionCatalogue B hc l SP p := hCat
      unfold u v leadingWindowRootWeight leadingPhysicalWeight
      rw [ite_eq_left hGood,ite_eq_left hh,ite_eq_left hs,hF]
    exact ⟨⟨p,show v p ≠ 0 from he ▸ hu⟩,⟨rfl,hY⟩,he⟩
  have hRev (p : Function.support v) : ∃ c : Function.support u, Rel c.val p.val := by
    let a := p.val
    have hv : v a ≠ 0 := p.property
    have hCat : windowCatalogue B σ = physicalUnionCatalogue B hc l SP a := by
      by_contra hn
      exact hv (by simp only [v,hn,ite_false])
    have hGood : Disjoint (B.curves.trace a.2.val) a.1.val ∧
        a.2.val ∉ boundaryCatalogue B (normalizedPiece B hc l SP a.1) ∧
        isLeadingPhysicalExteriorPair B hc l beta SP W a.1 a.2.val := by
      by_contra hn
      exact hv (by simp only [v,hCat,ite_true,leadingPhysicalWeight,hn,ite_false])
    have hAct : physicalCarrierFibre B hc h SP R j f a.1 ≠ 0 := by
      intro hz
      apply hv
      unfold v leadingPhysicalWeight
      rw [ite_eq_left hCat,ite_eq_left hGood,hz,zero_mul]
    obtain ⟨c,⟨hcMark,hY,hEligible,hF⟩,_⟩ := leading_physical_pair_window_exact B hc l beta SP h R hR j f hf
      a.1 a.2.val hGood.1 hGood.2.1 hGood.2.2 hAct σ hCat
    have hShort : B.curves.length (σ.val c.2) ≤ L := by
      rw [hcMark]
      exact ((mem_actualSimpleFamily B L _).mp a.2.property).1
    have he : u c = v a := by
      have hh := And.intro hEligible hShort
      unfold u v leadingWindowRootWeight leadingPhysicalWeight
      rw [ite_eq_left hh,ite_eq_left hCat,ite_eq_left hGood,hF,hcMark]
    exact ⟨⟨c,show u c ≠ 0 from he.symm ▸ hv⟩,⟨hcMark,hY⟩⟩
  choose map hMap hValue using hFwd
  have hInject : Function.Injective map := by
    intro c d he
    have hRel := hMap d
    rw [←he] at hRel
    have hA := hMap c
    apply Subtype.ext
    apply Prod.ext
    · apply childImage_injective B hc l beta (nativeTuple B hc l σ)
        (nativeTuple_injective B hc l σ) (nativeTuple_simple B hc l σ) (nativeTuple_disjoint B hc l σ)
      exact hA.2.symm.trans hRel.2
    · exact σ.property.1 (hA.1.trans hRel.1.symm)
  have hSurject : Function.Surjective map := by
    intro p
    obtain ⟨c,hc⟩ := hRev p
    refine ⟨c,Subtype.ext (Prod.ext ?_ ?_)⟩
    · exact Subtype.ext ((hMap c).2.trans hc.2.symm)
    · exact Subtype.ext ((hMap c).1.symm.trans hc.1)
  let hEquiv := Equiv.ofBijective map ⟨hInject,hSurject⟩
  change (∑ c : C,u c) = ∑' p : P,v p
  rw [← tsum_fintype (L := .unconditional C)]
  calc
    _ = ∑' c : Function.support u,u c.val := (tsum_subtype_eq_of_support_subset Subset.rfl).symm
    _ = ∑' c : Function.support u,v (hEquiv c).val := by
      apply tsum_congr
      intro c
      exact hValue c
    _ = ∑' p : Function.support v,v p.val := hEquiv.tsum_eq (fun p => v p.val)
    _ = _ := tsum_subtype_eq_of_support_subset Subset.rfl

/-- The actual leading physical pair has exactly the ordinary factorial
multiplicity of its original union catalogue, independently of its weight. -/
private theorem leading_mixed_pair_factorial
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞)
    (p : MixedPhysicalPairs B hc SP L) :
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    let V := leadingPhysicalWeight B hc h l beta SP W R L j f q p
    (∑' w : AllWindows B W, (w.1.factorial : ℝ≥0∞)⁻¹*
      if windowCatalogue B w.2 = physicalUnionCatalogue B hc l SP p then V else 0) = V := by
  intro W V
  by_cases hv : V = 0
  · simp only [hv,ite_self,mul_zero,tsum_zero]
  have hp : Disjoint (B.curves.trace p.2.val) p.1.val ∧
      p.2.val ∉ boundaryCatalogue B (normalizedPiece B hc l SP p.1) ∧
      isLeadingPhysicalExteriorPair B hc l beta SP W p.1 p.2.val := by
    by_contra hn
    exact hv (by unfold V leadingPhysicalWeight; rw [ite_eq_right hn])
  have hAct : physicalCarrierFibre B hc h SP R j f p.1 ≠ 0 := by
    intro hz
    exact hv (by unfold V leadingPhysicalWeight; rw [ite_eq_left hp,hz,zero_mul])
  obtain ⟨hLen,hSimple⟩ := (mem_actualSimpleFamily B L _).mp p.2.property
  obtain ⟨r,_,σ,_,_,hCat,_⟩ := nonzero_exterior_waist_has_bounded_window B hc h l beta SP
    R L hR j f hf p.1 p.2.val hSimple hLen hp.1 hp.2.1 hAct
  let F : ShortCatalogue B W := windowCatalogueOf B W ⟨r,σ⟩
  have hF : F.val = physicalUnionCatalogue B hc l SP p := hCat
  let E := (windowCatalogueOf B W) ⁻¹' {F}
  let G (w : AllWindows B W) := (w.1.factorial : ℝ≥0∞)⁻¹*V
  have hc (w : AllWindows B W) :
      w ∈ E ↔ windowCatalogue B w.2 = physicalUnionCatalogue B hc l SP p := by
    change windowCatalogueOf B W w = F ↔ _
    constructor
    · intro he
      exact (congrArg Subtype.val he).trans hF
    · intro he
      exact Subtype.ext (he.trans hF.symm)
  have hfin : Finite (CatalogueFibre B W F) := Finite.of_equiv (WindowsOverCatalogue B F)
    ((catalogueFibreSigmaEquiv B W F).trans (sigmaCatalogueFibreEquiv B W F)).symm
  let _ := Fintype.ofFinite (CatalogueFibre B W F)
  calc
    _ = ∑' w : AllWindows B W,E.indicator G w := by
      apply tsum_congr
      intro w
      by_cases hw : w∈E
      · rw [ite_eq_left ((hc w).mp hw),indicator_of_mem hw]
      · rw [ite_eq_right (fun he => hw ((hc w).mpr he)),indicator_of_notMem hw,mul_zero]
    _ = ∑' w : E,G w.val := (tsum_subtype E G).symm
    _ = ∑' w : CatalogueFibre B W F,(F.val.card.factorial : ℝ≥0∞)⁻¹*V := by
      change (∑' w : CatalogueFibre B W F,G w.val) = _
      apply tsum_congr
      intro w
      have hr : w.val.1 = F.val.card := (windowCatalogue_card B w.val.2).symm.trans
        (congrArg Finset.card (congrArg Subtype.val w.property))
      dsimp only [G]
      rw [hr]
    _ = _ := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ←Nat.card_eq_fintype_card,all_window_catalogue_fibre_card B W F,←mul_assoc,
        ENNReal.mul_inv_cancel (by exact_mod_cast Nat.factorial_ne_zero F.val.card)
          (ENNReal.natCast_ne_top _),one_mul]

/-- The direct physical leading mixed sum is exactly the ordered-cut
sum with one inverse edge factorial. Its two root positions are distinct
roles, so there is no additional symmetry factor. -/
theorem original_mixed_leading_ordered_window_expansion
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    physicalMixedLeadingExteriorSum B hc h l beta SP R L j f q =
      ∑' r : ℕ,(r.factorial : ℝ≥0∞)⁻¹*
        ∑' σ : Window B r W,leadingMixedWindowSum B hc h l beta σ R L j f q := by
  intro W
  let P := MixedPhysicalPairs B hc SP L
  let V := leadingPhysicalWeight B hc h l beta SP W R L j f q
  let A (w : AllWindows B W) (p : P) := (w.1.factorial : ℝ≥0∞)⁻¹*
    if windowCatalogue B w.2 = physicalUnionCatalogue B hc l SP p then V p else 0
  symm
  calc
    _ = ∑' w : AllWindows B W,∑' p : P,A w p := by
      rw [ENNReal.tsum_sigma']
      apply tsum_congr
      intro r
      rw [←ENNReal.tsum_mul_left]
      apply tsum_congr
      intro σ
      rw [leading_mixed_window_eq_physical B hc h l beta SP σ R L hR j f hf q,
        ←ENNReal.tsum_mul_left]
    _ = ∑' p : P,∑' w : AllWindows B W,A w p := ENNReal.tsum_comm
    _ = ∑' p : P,V p := tsum_congr (leading_mixed_pair_factorial B hc h l beta SP R L hR j f hf q)
    _ = _ := by
      rw [ENNReal.tsum_prod']
      unfold physicalMixedLeadingExteriorSum physicalMixedLeadingExteriorSumAtBoundary
      apply tsum_congr
      intro Y
      rw [tsum_fintype,Finset.mul_sum]
      simp only [mul_ite,mul_zero]
      unfold V leadingPhysicalWeight
      exact (Finset.sum_subtype (actualSimpleFamily B L) (fun _ => Iff.rfl)
        (fun γ => if Disjoint (B.curves.trace γ) Y.val ∧
          γ ∉ boundaryCatalogue B (normalizedPiece B hc l SP Y) ∧
          isLeadingPhysicalExteriorPair B hc l beta SP W Y γ then
            physicalCarrierFibre B hc h SP R j f Y*q (B.curves.length γ) else 0)).symm

/-- Only the true root cap contributes to the exact cut sum; the extra
exterior edge costs one additional rank. -/
theorem original_mixed_leading_finite_window_expansion
    (R L : ℝ) (hR : 0 ≤ R) (j : ℕ)
    (f : (Fin j → PSL2) → ℝ≥0∞) (hf : Measurable f) (q : ℝ → ℝ≥0∞) :
    let W := max (4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)) L
    physicalMixedLeadingExteriorSum B hc h l beta SP R L j f q =
      ∑ r ∈ Finset.range (rootCap R j+4),(r.factorial : ℝ≥0∞)⁻¹*
        ∑' σ : Window B r W,leadingMixedWindowSum B hc h l beta σ R L j f q := by
  intro W
  rw [original_mixed_leading_ordered_window_expansion B hc h l beta SP R L hR j f hf q]
  apply tsum_eq_sum
  intro r hr
  have hRank : rootCap R j+3 < r := by
    have h : rootCap R j+4 ≤ r := by simpa only [Finset.mem_range,not_lt] using hr
    omega
  have hZero (σ : Window B r W) : leadingMixedWindowSum B hc h l beta σ R L j f q = 0 := by
    unfold leadingMixedWindowSum
    apply Finset.sum_eq_zero
    intro p _
    apply ite_eq_right
    intro hp
    let D := descriptor B hc l beta σ
    have hh := window_marked_internal_count D p.1 p.2 hp.1.2.1 hp.1.2.2.1
    have hv := hp.1.1
    have hDeg : CutGraphData.degree D p.1 = slotCount D p.1 := by
      simp only [CutGraphData.degree,slotCount,Fintype.card_subtype]
    change 2*D.genus p.1+D.boundaryCount p.1 ≤ rootCap R j+2 at hv
    rw [CutGraphData.boundaryCount_eq D p.1,hDeg] at hv
    omega
  simp only [hZero,tsum_zero,mul_zero]


end WP.V5.Stage1.MixedCarrierWaist
