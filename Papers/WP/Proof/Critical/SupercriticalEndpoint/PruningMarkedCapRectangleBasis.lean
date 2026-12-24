import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningMarkedCapPointMeasure
import Papers.WP.Proof.Probability.NNRealWindowBasis
import Papers.WP.Proof.RandomGeometry.V5Dense.DenseCapIntensity

/-! Rational rectangles give continuity windows for the exact intensity of
Lemma 18.2 on the score and strictly positive mark space. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.PruningCapScoreComparison

open Set Topology MeasureTheory WP.Probability WP.RandomGeometry WP.V5.DenseCapCount
open scoped Topology NNReal ENNReal

abbrev CapPositiveMark := Set.Ioi (0 : ℝ)

/-- Equation (18.5)'s Gamma factor, restricted to its positive support. -/
def positiveCapMarkIntensity : Measure CapPositiveMark :=
  (capMarkGammaLaw : Measure ℝ).comap Subtype.val

private theorem positiveCapMarkIntensity_apply (B : Set CapPositiveMark) :
    positiveCapMarkIntensity B = (capMarkGammaLaw : Measure ℝ) (Subtype.val '' B) := by
  have he : MeasurableEmbedding (Subtype.val : CapPositiveMark → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  exact he.comap_apply _ B

instance : IsFiniteMeasure positiveCapMarkIntensity where
  measure_univ_lt_top := by
    rw [positiveCapMarkIntensity_apply]
    exact measure_lt_top _ _

private instance : NullSingletonClass positiveCapMarkIntensity := by
  constructor
  intro a
  rw [positiveCapMarkIntensity_apply, Set.image_singleton]
  exact withDensity_absolutelyContinuous (volume : Measure ℝ) _ (measure_singleton _)

/-- The original joint intensity (2t\,dt\,v^{-1/2}e^{-v}\,dv/\sqrt\pi). -/
def capScoreMarkIntensity : Measure CapScoreMarkSpace :=
  quadraticLengthIntensity.prod positiveCapMarkIntensity

instance : IsLocallyFiniteMeasure capScoreMarkIntensity := by
  unfold capScoreMarkIntensity
  infer_instance

instance : capScoreMarkIntensity.Regular := inferInstance

theorem positiveCapMarkIntensity_Ioc (a b : CapPositiveMark) :
    positiveCapMarkIntensity (Ioc a b) = (capMarkGammaLaw : Measure ℝ) (Ioc (a : ℝ) b) := by
  rw [positiveCapMarkIntensity_apply]
  congr 1
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact hv
  · intro hx
    exact ⟨⟨x, a.property.trans hx.1⟩, hx, rfl⟩

private abbrev PositiveRat := {a : ℚ // 0 < a}

private def realMark (a : PositiveRat) : CapPositiveMark :=
  ⟨(a.val : ℝ), by
    show 0 < (a.val : ℝ)
    exact_mod_cast a.property⟩

private lemma realMark_le {a b : PositiveRat} : realMark a ≤ realMark b ↔ a ≤ b := by
  change (a.val : ℝ) ≤ b.val ↔ a.val ≤ b.val
  exact Rat.cast_le

private lemma realMark_max (a b : PositiveRat) : realMark (max a b) = max (realMark a) (realMark b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (realMark_le.mpr h)]
  · rw [max_eq_left h, max_eq_left (realMark_le.mpr h)]

private lemma realMark_min (a b : PositiveRat) : realMark (min a b) = min (realMark a) (realMark b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left (realMark_le.mpr h)]
  · rw [min_eq_right h, min_eq_right (realMark_le.mpr h)]

private def capMarkRationalWindow (a b : PositiveRat) : RelCompactBorelWindow CapPositiveMark :=
  capMarkIocWindow (realMark a) (realMark b)

private def capRationalMarkWindows : Set (RelCompactBorelWindow CapPositiveMark) :=
  range (fun ab : PositiveRat × PositiveRat => capMarkRationalWindow ab.1 ab.2)

private theorem exists_capMarkRationalWindow (U : Set CapPositiveMark) (hU : IsOpen U)
    (x : CapPositiveMark) (hx : x ∈ U) :
    ∃ a b : PositiveRat, x ∈ interior (capMarkRationalWindow a b).carrier ∧
      (capMarkRationalWindow a b).carrier ⊆ U := by
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (x : ℝ) hx
  obtain ⟨a, hax, hxa⟩ := exists_rat_btwn
    (show max 0 ((x : ℝ) - ε) < (x : ℝ) from max_lt x.property (by linarith))
  obtain ⟨b, hxb, hbx⟩ := exists_rat_btwn (show (x : ℝ) < (x : ℝ) + ε by linarith)
  have ha : 0 < (a : ℝ) := (le_max_left _ _).trans_lt hax
  have hb : 0 < (b : ℝ) := x.property.trans hxb
  refine ⟨⟨a, by exact_mod_cast ha⟩, ⟨b, by exact_mod_cast hb⟩, ?_, ?_⟩
  · apply (isOpen_Ioo.preimage continuous_subtype_val).subset_interior_iff.mpr ?_ ⟨hxa, hxb⟩
    exact fun _ hy => ⟨hy.1, hy.2.le⟩
  · intro y hy
    apply hball
    change dist (y : ℝ) (x : ℝ) < ε
    rw [Real.dist_eq, abs_lt]
    have hy' : (a : ℝ) < (y : ℝ) ∧ (y : ℝ) ≤ b := hy
    exact ⟨by linarith [hy'.1, le_max_right (0 : ℝ) ((x : ℝ) - ε)], by linarith [hy'.2]⟩

private theorem capMarkRationalWindow_continuity (a b : PositiveRat) :
    positiveCapMarkIntensity (frontier (capMarkRationalWindow a b).carrier) = 0 := by
  change positiveCapMarkIntensity (frontier (Ioc (realMark a) (realMark b))) = 0
  by_cases hab : (realMark a : ℝ) < (realMark b : ℝ)
  · unfold realMark at hab
    have hcoe : Continuous (Subtype.val : CapPositiveMark → ℝ) := continuous_subtype_val
    apply measure_mono_null (hcoe.frontier_preimage_subset (Ioc (a.val : ℝ) b.val))
    rw [frontier_Ioc hab, positiveCapMarkIntensity_apply]
    apply measure_mono_null (image_preimage_subset _ _)
    apply measure_union_null <;>
      exact withDensity_absolutelyContinuous (volume : Measure ℝ) _ (measure_singleton _)
  · rw [Ioc_eq_empty_of_le (show realMark b ≤ realMark a from le_of_not_gt hab),
      frontier_empty, measure_empty]

private theorem capMarkRationalWindows_basis :
    ContinuityWindowBasis CapPositiveMark positiveCapMarkIntensity capRationalMarkWindows := by
  classical
  let one : PositiveRat := ⟨1, by norm_num⟩
  refine ⟨countable_range _, ⟨capMarkRationalWindow one one, ⟨(one, one), rfl⟩, Ioc_self _⟩,
    ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨c, d⟩, rfl⟩
    refine ⟨capMarkRationalWindow (max a c) (min b d), ⟨(max a c, min b d), rfl⟩, ?_⟩
    change Ioc (realMark (max a c)) (realMark (min b d)) = _
    rw [realMark_max, realMark_min, ← Ioc_inter_Ioc]
    rfl
  · rintro _ ⟨⟨a, b⟩, rfl⟩ _ ⟨⟨c, d⟩, rfl⟩
    by_cases hcd : c ≤ d
    · let L := capMarkRationalWindow a (min b c)
      let R := capMarkRationalWindow (max a d) b
      refine ⟨{L, R}, ?_, ?_, ?_⟩
      · intro E hE
        simp only [Finset.mem_insert, Finset.mem_singleton] at hE
        rcases hE with rfl | rfl
        · exact ⟨(a, min b c), rfl⟩
        · exact ⟨(max a d, b), rfl⟩
      · have hd : Disjoint L.carrier R.carrier := by
          apply Set.disjoint_left.mpr
          intro x hx hy
          change x ∈ Ioc (realMark a) (realMark (min b c)) at hx
          change x ∈ Ioc (realMark (max a d)) (realMark b) at hy
          rw [realMark_min, mem_Ioc, le_min_iff] at hx
          rw [realMark_max, mem_Ioc, max_lt_iff] at hy
          exact (hx.2.2.trans (realMark_le.mpr hcd)).not_gt hy.1.2
        intro C hC D hD hne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
        rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
        · exact (hne rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hne rfl).elim
      · have he : (⋃ E ∈ ({L, R} : Finset (RelCompactBorelWindow CapPositiveMark)), E.carrier) =
            L.carrier ∪ R.carrier := by
          ext x
          constructor
          · intro hx
            obtain ⟨E, hE, hx⟩ := mem_iUnion₂.mp hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hE
            rcases hE with rfl | rfl
            · exact Or.inl hx
            · exact Or.inr hx
          · rintro (hx | hx)
            · exact mem_iUnion₂.mpr ⟨L, by simp, hx⟩
            · exact mem_iUnion₂.mpr ⟨R, by simp, hx⟩
        rw [he]
        ext x
        simp only [mem_union, capMarkRationalWindow, capMarkIocWindow, L, R,
          realMark_min, realMark_max, mem_sdiff, mem_Ioc, max_lt_iff, le_min_iff]
        constructor
        · rintro (⟨hax, hxb, hxc⟩ | ⟨⟨hax, hdx⟩, hxb⟩)
          · exact ⟨⟨hax, hxb⟩, fun hc => hxc.not_gt hc.1⟩
          · exact ⟨⟨hax, hxb⟩, fun hc => hdx.not_ge hc.2⟩
        · rintro ⟨⟨hax, hxb⟩, hnot⟩
          by_cases hxc : x ≤ realMark c
          · exact Or.inl ⟨hax, hxb, hxc⟩
          · exact Or.inr ⟨⟨hax, lt_of_not_ge (fun hxd => hnot ⟨lt_of_not_ge hxc, hxd⟩)⟩, hxb⟩
    · let L := capMarkRationalWindow a b
      refine ⟨{L}, ?_, ?_, ?_⟩
      · intro E hE
        obtain rfl := Finset.mem_singleton.mp hE
        exact ⟨(a, b), rfl⟩
      · intro C hC D hD hne
        exact (hne ((Finset.mem_singleton.mp hC).trans (Finset.mem_singleton.mp hD).symm)).elim
      · have he : (capMarkRationalWindow c d).carrier = ∅ :=
          Ioc_eq_empty_of_le (realMark_le.mpr (le_of_not_ge hcd))
        rw [he, sdiff_empty]
        simp [L]
  · rintro _ ⟨⟨a, b⟩, rfl⟩
    exact capMarkRationalWindow_continuity a b
  · intro K U hK hU hKU
    let I := {ab : PositiveRat × PositiveRat // (capMarkRationalWindow ab.1 ab.2).carrier ⊆ U}
    let W : I → RelCompactBorelWindow CapPositiveMark := fun i => capMarkRationalWindow i.val.1 i.val.2
    have hcover : K ⊆ ⋃ i : I, interior (W i).carrier := by
      intro x hx
      obtain ⟨a, b, hxi, hsub⟩ := exists_capMarkRationalWindow U hU x (hKU hx)
      exact mem_iUnion.mpr ⟨⟨(a, b), hsub⟩, hxi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun i : I => interior (W i).carrier) (fun _ => isOpen_interior) hcover
    refine ⟨t.image W, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact ⟨i.val, rfl⟩
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact interior_mono (subset_biUnion_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)) hxi
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact i.property hxB

/-- Product windows with rational score endpoints and rational positive marks. -/
def capRationalRectangleWindows : Set (RelCompactBorelWindow CapScoreMarkSpace) :=
  (fun p : RelCompactBorelWindow ℝ≥0 × RelCompactBorelWindow CapPositiveMark =>
      capProductWindow p.1 p.2) '' (nnrealRationalWindows ×ˢ capRationalMarkWindows)

/-- Every basis element is a score rational interval times a positive-mark interval. -/
theorem capRationalRectangleWindow_shape {B : RelCompactBorelWindow CapScoreMarkSpace}
    (hB : B ∈ capRationalRectangleWindows) :
    ∃ (s t : ℚ) (a b : CapPositiveMark), B =
      capProductWindow (nnrealRationalWindow s t) (capMarkIocWindow a b) := by
  obtain ⟨⟨_, _⟩, ⟨⟨⟨s, t⟩, rfl⟩, ⟨⟨a, b⟩, rfl⟩⟩, rfl⟩ := hB
  exact ⟨s, t, realMark a, realMark b, rfl⟩

private theorem capRationalRectangleWindow_mem {B : RelCompactBorelWindow ℝ≥0}
    {A : RelCompactBorelWindow CapPositiveMark}
    (hB : B ∈ nnrealRationalWindows) (hA : A ∈ capRationalMarkWindows) :
    capProductWindow B A ∈ capRationalRectangleWindows :=
  ⟨(B, A), ⟨hB, hA⟩, rfl⟩

private theorem capRationalRectangleWindow_local
    (U : Set CapScoreMarkSpace) (hU : IsOpen U) (x : CapScoreMarkSpace) (hx : x ∈ U) :
    ∃ B ∈ capRationalRectangleWindows, x ∈ interior B.carrier ∧ B.carrier ⊆ U := by
  obtain ⟨S, A, hS, hA, hxS, hxA, hsub⟩ := isOpen_prod_iff.mp hU x.1 x.2 hx
  obtain ⟨s, t, hxi, hSsub⟩ := exists_nnrealRationalWindow S hS x.1 hxS
  obtain ⟨a, b, hxm, hAsub⟩ := exists_capMarkRationalWindow A hA x.2 hxA
  refine ⟨capProductWindow (nnrealRationalWindow s t) (capMarkRationalWindow a b),
    capRationalRectangleWindow_mem ⟨(s, t), rfl⟩ ⟨(a, b), rfl⟩, ?_, ?_⟩
  · change x ∈ interior ((nnrealRationalWindow s t).carrier ×ˢ (capMarkRationalWindow a b).carrier)
    rw [interior_prod_eq]
    exact ⟨hxi, hxm⟩
  · exact (prod_mono hSsub hAsub).trans hsub

private theorem capRationalRectangleWindow_difference
    {B₁ B₂ : RelCompactBorelWindow ℝ≥0} {A₁ A₂ : RelCompactBorelWindow CapPositiveMark}
    (hB₁ : B₁ ∈ nnrealRationalWindows) (hB₂ : B₂ ∈ nnrealRationalWindows)
    (hA₁ : A₁ ∈ capRationalMarkWindows) (hA₂ : A₂ ∈ capRationalMarkWindows) :
    ∃ F : Finset (RelCompactBorelWindow CapScoreMarkSpace),
      (∀ C ∈ F, C ∈ capRationalRectangleWindows) ∧
      (∀ C ∈ F, ∀ D ∈ F, C ≠ D → Disjoint C.carrier D.carrier) ∧
      (⋃ C ∈ F, C.carrier) = (capProductWindow B₁ A₁).carrier \ (capProductWindow B₂ A₂).carrier := by
  classical
  let hB := nnrealRationalWindows_basis quadraticLengthIntensity
  let hA := capMarkRationalWindows_basis
  obtain ⟨I, hI, hIeq⟩ := hB.intersection B₁ hB₁ B₂ hB₂
  obtain ⟨L₀, hL₀, hLdis, hLeq⟩ := hB.difference B₁ hB₁ B₂ hB₂
  obtain ⟨R₀, hR₀, hRdis, hReq⟩ := hA.difference A₁ hA₁ A₂ hA₂
  let l := fun B => capProductWindow B A₁
  let r := capProductWindow I
  let L := L₀.image l
  let R := R₀.image r
  have hl {B : RelCompactBorelWindow ℝ≥0} (h : B ∈ L₀) :
      B.carrier ⊆ B₁.carrier \ B₂.carrier := by
    rw [← hLeq]
    exact subset_biUnion_of_mem h
  have hcross {C D : RelCompactBorelWindow CapScoreMarkSpace} (hC : C ∈ L) (hD : D ∈ R) :
      Disjoint C.carrier D.carrier := by
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hD
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hy' : x.1 ∈ B₁.carrier ∩ B₂.carrier := hIeq ▸ hy.1
    exact (hl hB hx.1).2 hy'.2
  refine ⟨L ∪ R, ?_, ?_, ?_⟩
  · intro C hC
    rcases Finset.mem_union.mp hC with hC | hC
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
      exact capRationalRectangleWindow_mem (hL₀ _ hB) hA₁
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
      exact capRationalRectangleWindow_mem hI (hR₀ _ hA)
  · intro C hC D hD hne
    rcases Finset.mem_union.mp hC with hC | hC <;> rcases Finset.mem_union.mp hD with hD | hD
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.mp hD
      exact (hLdis _ hB _ hB' (fun e => hne (congrArg l e))).set_prod_left _ _
    · exact hcross hC hD
    · exact (hcross hD hC).symm
    · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hD
      exact (hRdis _ hA _ hA' (fun e => hne (congrArg r e))).set_prod_right _ _
  · ext x
    change x ∈ (⋃ C ∈ L ∪ R, C.carrier) ↔
      x ∈ (B₁.carrier ×ˢ A₁.carrier) \ (B₂.carrier ×ˢ A₂.carrier)
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp hx
      rcases Finset.mem_union.mp hC with hC | hC
      · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        exact ⟨⟨(hl hB hxC.1).1, hxC.2⟩, fun hv => (hl hB hxC.1).2 hv.1⟩
      · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
        have hxI : x.1 ∈ B₁.carrier ∩ B₂.carrier := hIeq ▸ hxC.1
        have hxR : x.2 ∈ A₁.carrier \ A₂.carrier := hReq ▸ mem_iUnion₂.mpr ⟨A, hA, hxC.2⟩
        exact ⟨⟨hxI.1, hxR.1⟩, fun hv => hxR.2 hv.2⟩
    · rintro ⟨hx, hnot⟩
      by_cases hx₂ : x.1 ∈ B₂.carrier
      · have hxA : x.2 ∈ A₁.carrier \ A₂.carrier := ⟨hx.2, fun h => hnot ⟨hx₂, h⟩⟩
        obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.mp (hReq.symm ▸ hxA)
        exact mem_iUnion₂.mpr ⟨r A, Finset.mem_union.mpr (Or.inr
          (Finset.mem_image.mpr ⟨A, hA, rfl⟩)), ⟨hIeq.symm ▸ ⟨hx.1, hx₂⟩, hxA⟩⟩
      · have hxB : x.1 ∈ B₁.carrier \ B₂.carrier := ⟨hx.1, hx₂⟩
        obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp (hLeq.symm ▸ hxB)
        exact mem_iUnion₂.mpr ⟨l B, Finset.mem_union.mpr (Or.inl
          (Finset.mem_image.mpr ⟨B, hB, rfl⟩)), ⟨hxB, hx.2⟩⟩

/-- The actual intensity has a countable semiring basis built from the windows
for which the original WP joint factorial moments are known. -/
theorem capRationalRectangleWindows_basis :
    ContinuityWindowBasis CapScoreMarkSpace capScoreMarkIntensity capRationalRectangleWindows := by
  classical
  let hB := nnrealRationalWindows_basis quadraticLengthIntensity
  let hA := capMarkRationalWindows_basis
  refine ⟨(nnrealRationalWindows_countable.prod hA.countable).image _, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨B, hBmem, hBempty⟩ := hB.empty_mem
    obtain ⟨A, hAmem, _⟩ := hA.empty_mem
    exact ⟨capProductWindow B A, capRationalRectangleWindow_mem hBmem hAmem,
      by simp [capProductWindow, hBempty]⟩
  · rintro _ ⟨⟨B₁, A₁⟩, ⟨hB₁, hA₁⟩, rfl⟩ _ ⟨⟨B₂, A₂⟩, ⟨hB₂, hA₂⟩, rfl⟩
    obtain ⟨B, hBmem, hBeq⟩ := hB.intersection B₁ hB₁ B₂ hB₂
    obtain ⟨A, hAmem, hAeq⟩ := hA.intersection A₁ hA₁ A₂ hA₂
    exact ⟨capProductWindow B A, capRationalRectangleWindow_mem hBmem hAmem,
      by simp [capProductWindow, hBeq, hAeq, prod_inter_prod]⟩
  · rintro _ ⟨⟨B₁, A₁⟩, ⟨hB₁, hA₁⟩, rfl⟩ _ ⟨⟨B₂, A₂⟩, ⟨hB₂, hA₂⟩, rfl⟩
    exact capRationalRectangleWindow_difference hB₁ hB₂ hA₁ hA₂
  · rintro _ ⟨⟨B, A⟩, ⟨hBmem, hAmem⟩, rfl⟩
    change capScoreMarkIntensity (frontier (B.carrier ×ˢ A.carrier)) = 0
    rw [frontier_prod_eq]
    apply measure_union_null
    · rw [capScoreMarkIntensity, Measure.prod_prod, hA.continuity A hAmem, mul_zero]
    · rw [capScoreMarkIntensity, Measure.prod_prod, hB.continuity B hBmem, zero_mul]
  · intro K U hK hU hKU
    let I := {B : RelCompactBorelWindow CapScoreMarkSpace //
      B ∈ capRationalRectangleWindows ∧ B.carrier ⊆ U}
    have hc : K ⊆ ⋃ B : I, interior B.val.carrier := by
      intro x hx
      obtain ⟨B, hB, hxi, hBU⟩ := capRationalRectangleWindow_local U hU x (hKU hx)
      exact mem_iUnion.mpr ⟨⟨B, hB, hBU⟩, hxi⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover
      (fun B : I => interior B.val.carrier) (fun _ => isOpen_interior) hc
    refine ⟨t.image Subtype.val, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact i.property.1
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (ht hx)
      exact interior_mono (subset_biUnion_of_mem (Finset.mem_image.mpr ⟨i, hi, rfl⟩)) hxi
    · intro x hx
      obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hB
      exact i.property.2 hxB

end WP.V5.Stage1.PruningCapScoreComparison
