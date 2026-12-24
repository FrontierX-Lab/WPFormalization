import Papers.WP.Proof.Geometry.FiniteReflectionChamberFold
import Papers.WP.Proof.Geometry.ActualPantsMirrorBandGeometry
import Papers.WP.Proof.Geometry.CompactCuspLowStrips

/-! Three separated open regions in the actual even reflection quotient,
with compact complement and points escaping every compact set in each region. -/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped UpperHalfPlane MatrixGroups Topology
open Set Metric

namespace WP.V5.Local.BorderedSource

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicCusps

private theorem isCompact_prescribedPantsChamber_above (R₀ R₁ r x δ : ℝ)
    (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r) (hδ : 0 < δ) :
    IsCompact (finiteReflectionChamber (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr) ∩
      {z : ℍ | δ ≤ z.im}) := by
  let C := finiteReflectionChamber (prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr)
  let K := (cuspCoordinates (1 : SL(2, ℝ))).symm ''
    (Icc (-R₁) R₁ ×ˢ Icc (Real.log δ) (Real.log R₁))
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).image (cuspCoordinates (1 : SL(2, ℝ))).symm.continuous
  apply hK.of_isClosed_subset
    ((isClosed_finiteReflectionChamber _).inter (isClosed_le continuous_const UpperHalfPlane.continuous_im))
  rintro z ⟨hzC, hzδ⟩
  have hzDisk := (mem_prescribedPantsReflectionChamber_iff R₀ R₁ r x hR₀ hR₁ hr z).mp hzC
  have hRe : |z.re| ≤ R₁ := by
    apply (sq_le_sq₀ (abs_nonneg _) hR₁.le).mp
    rw [sq_abs]
    nlinarith only [hzDisk.2.1, sq_nonneg z.im]
  have hIm : z.im ≤ R₁ := by
    apply (sq_le_sq₀ z.im_pos.le hR₁.le).mp
    nlinarith only [hzDisk.2.1, sq_nonneg z.re]
  refine ⟨cuspCoordinates (1 : SL(2, ℝ)) z, ?_, (cuspCoordinates _).symm_apply_apply z⟩
  have hPair : cuspCoordinates (1 : SL(2, ℝ)) z = (z.re, Real.log z.im) := by
    change (((1 : SL(2, ℝ))⁻¹ • z).re, Real.log ((1 : SL(2, ℝ))⁻¹ • z).im) = _
    rw [inv_one, one_smul]
  rw [hPair]
  exact ⟨abs_le.mp hRe,
    ⟨Real.log_le_log hδ hzδ, Real.log_le_log z.im_pos hIm⟩⟩

/-- The actual three-mirror even quotient has three open divergent regions
separated by a compact subset, independently of cusp tangencies. -/
theorem prescribedPantsReflectionChamber_separated_escaping_regions
    (R₀ R₁ r x : ℝ) (hR₀ : 0 < R₀) (hR₁ : 0 < R₁) (hr : 0 < r)
    (hRing : R₀ < R₁) (hInner : R₀ + r ≤ x) (hOuter : x + r ≤ R₁)
    (o : ℍ) (ho : ∀ i, 0 < ((prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr i)⁻¹ • o).re) :
    let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
    let Γ := finiteReflectionChamberEvenGroup P o ho
    ∃ U : Fin 3 → Set (OrbitSurface Γ),
      (∀ i, IsOpen (U i)) ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧
      IsCompact (⋃ i, U i)ᶜ ∧
      ∀ (i : Fin 3) (K : Set (OrbitSurface Γ)), IsCompact K →
        ∃ p ∈ U i, p ∉ K := by
  let P := prescribedPantsMirrorFrames R₀ R₁ r x hR₀ hR₁ hr
  let C := finiteReflectionChamber P
  let Γ := finiteReflectionChamberEvenGroup P o ho
  let Y := OrbitSurface Γ
  let δ := min R₀ r / 2
  have hδ : 0 < δ := div_pos (lt_min hR₀ hr) (by norm_num)
  have hδ₀ : δ < R₀ := by dsimp [δ]; linarith [min_le_left R₀ r]
  have hδr : δ < r := by dsimp [δ]; linarith [min_le_right R₀ r]
  have hDisjoint := prescribedPantsMirrorFrames_disjoint R₀ R₁ r x hR₀ hR₁ hr hRing hInner hOuter
  obtain ⟨F, hF, hLeft, hRight, hCover⟩ := exists_finiteReflectionChamberFold P hDisjoint o ho 0
  let f : Y → ℍ := Subtype.val ∘ F
  have hf : Continuous f := continuous_subtype_val.comp hF
  let S : Fin 3 → Set ℝ := ![Iio 0, Ioo 0 x, Ioi x]
  let U : Fin 3 → Set Y := fun i => {p | (f p).im < δ ∧ (f p).re ∈ S i}
  have hOpen (i : Fin 3) : IsOpen (S i) := by
    fin_cases i
    · exact isOpen_Iio
    · exact isOpen_Ioo
    · exact isOpen_Ioi
  have hDis (i j : Fin 3) (hne : i ≠ j) : Disjoint (S i) (S j) := by
    rw [Set.disjoint_left]
    intro a ha hb
    fin_cases i <;> fin_cases j
    · exact hne rfl
    · exact (ha : a < 0).not_gt (hb : 0 < a ∧ a < x).1
    · linarith [show a < 0 from ha, show x < a from hb]
    · exact (hb : a < 0).not_gt (ha : 0 < a ∧ a < x).1
    · exact hne rfl
    · exact (ha : 0 < a ∧ a < x).2.not_gt (hb : x < a)
    · linarith [show x < a from ha, show a < 0 from hb]
    · exact (hb : 0 < a ∧ a < x).2.not_gt (ha : x < a)
    · exact hne rfl
  have hUnion : (⋃ i, U i) = {p | (f p).im < δ} := by
    ext p
    constructor
    · intro hp
      obtain ⟨i, hi⟩ := mem_iUnion.mp hp
      exact hi.1
    · intro hp
      let y := (f p).im
      have hy : 0 < y := (f p).im_pos
      have hyδ : y < δ := hp
      obtain ⟨h₀, h₁, h₂, h₃, h₄, he⟩ :=
        prescribedPantsReflectionChamber_three_horizontal_bands R₀ R₁ r x hR₀ hR₁ hr
          hRing hInner hOuter y hy (hyδ.trans hδ₀) (hyδ.trans hδr)
      let a := (f p).re
      have ha : a ∈ {a : ℝ | (⟨⟨a, y⟩, hy⟩ : ℍ) ∈ C} := by
        have hn : (⟨⟨a, y⟩, hy⟩ : ℍ) = f p := by
          apply UpperHalfPlane.ext_re_im <;> rfl
        rw [mem_ofPred_eq, hn]
        exact (F p).property
      change a ∈ _ at ha
      rw [he] at ha
      rcases ha with ((⟨ha₀, ha₁⟩ | ⟨ha₀, ha₁⟩) | ⟨ha₀, ha₁⟩)
      · exact mem_iUnion.mpr ⟨0, hp, lt_of_le_of_lt ha₁ (by linarith)⟩
      · refine mem_iUnion.mpr ⟨1, hp, ?_⟩
        change 0 < a ∧ a < x
        exact ⟨lt_of_lt_of_le (by linarith) ha₀, by linarith⟩
      · exact mem_iUnion.mpr ⟨2, hp, by change x < a; linarith⟩
  let K₀ := C ∩ {z : ℍ | δ ≤ z.im}
  have hK₀ : IsCompact K₀ := isCompact_prescribedPantsChamber_above R₀ R₁ r x δ hR₀ hR₁ hr hδ
  let π := OrbitSurface.projection Γ
  let ρ : ℍ → Y := fun z => π (reflectionLift (P 0) • z)
  have hCompact : IsCompact (π '' K₀ ∪ ρ '' K₀) :=
    (hK₀.image (OrbitSurface.continuous_projection Γ)).union
      (hK₀.image ((OrbitSurface.continuous_projection Γ).comp (continuous_const_smul _)))
  have hUnionComp : (⋃ i, U i)ᶜ = π '' K₀ ∪ ρ '' K₀ := by
    rw [hUnion]
    ext q
    change ¬(f q).im < δ ↔ q ∈ π '' K₀ ∪ ρ '' K₀
    constructor
    · intro h
      have hK : (F q).val ∈ K₀ := ⟨(F q).property, le_of_not_gt h⟩
      rcases hCover q with hq | hq
      · exact Or.inl ⟨_, hK, hq.symm⟩
      · exact Or.inr ⟨_, hK, hq.symm⟩
    · rintro (⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩)
      · have he : (F (π z)).val = z := congrArg Subtype.val (hLeft ⟨z, hz.1⟩)
        change ¬(F (π z)).val.im < δ
        rw [he]
        exact hz.2.not_gt
      · have he : (F (ρ z)).val = z := congrArg Subtype.val (hRight ⟨z, hz.1⟩)
        change ¬(F (ρ z)).val.im < δ
        rw [he]
        exact hz.2.not_gt
  refine ⟨U, ?_, ?_, hUnionComp.symm ▸ hCompact, ?_⟩
  · intro i
    exact (isOpen_lt (UpperHalfPlane.continuous_im.comp hf) continuous_const).inter
      ((hOpen i).preimage (UpperHalfPlane.continuous_re.comp hf))
  · intro i j hne
    rw [Set.disjoint_left]
    intro p hi hj
    exact Set.disjoint_left.mp (hDis i j hne) hi.2 hj.2
  · intro i K hK
    have hSmall : ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ p ∈ K, ε ≤ (f p).im := by
      by_cases hne : K.Nonempty
      · obtain ⟨p, _, hp⟩ := hK.exists_isMinOn hne (UpperHalfPlane.continuous_im.comp hf).continuousOn
        exact ⟨min δ (f p).im, lt_min hδ (f p).im_pos, min_le_left _ _,
          fun q hq => (min_le_right _ _).trans (hp hq)⟩
      · exact ⟨δ, hδ, le_rfl, fun p hp => (hne ⟨p, hp⟩).elim⟩
    obtain ⟨ε, hε, hεδ, hKLow⟩ := hSmall
    let y := ε / 2
    have hy : 0 < y := by dsimp [y]; positivity
    have hyε : y < ε := by dsimp [y]; linarith
    have hyδ := hyε.trans_le hεδ
    let u₀ := Real.sqrt (R₀ ^ 2 - y ^ 2)
    let u₁ := Real.sqrt (R₁ ^ 2 - y ^ 2)
    let u := Real.sqrt (r ^ 2 - y ^ 2)
    obtain ⟨h₀, h₁, h₂, h₃, h₄, he⟩ :=
      prescribedPantsReflectionChamber_three_horizontal_bands R₀ R₁ r x hR₀ hR₁ hr
        hRing hInner hOuter y hy (hyδ.trans hδ₀) (hyδ.trans hδr)
    have hA : ∃ a : ℝ, a ∈ S i ∧ (⟨⟨a, y⟩, hy⟩ : ℍ) ∈ C := by
      have hSpec (a : ℝ) :
          (⟨⟨a, y⟩, hy⟩ : ℍ) ∈ C ↔
            a ∈ Icc (-u₁) (-u₀) ∪ Icc u₀ (x - u) ∪ Icc (x + u) u₁ :=
        Set.ext_iff.mp he a
      fin_cases i
      · refine ⟨-u₀, by change -u₀ < 0; linarith, (hSpec _).mpr ?_⟩
        exact Or.inl (Or.inl ⟨h₀.le, le_rfl⟩)
      · refine ⟨u₀, ?_, (hSpec _).mpr (Or.inl (Or.inr ⟨le_rfl, h₂.le⟩))⟩
        change 0 < u₀ ∧ u₀ < x
        exact ⟨by linarith, by linarith⟩
      · refine ⟨x + u, by change x < x + u; linarith, (hSpec _).mpr ?_⟩
        exact Or.inr ⟨le_rfl, h₄.le⟩
    obtain ⟨a, ha, haC⟩ := hA
    let z : C := ⟨⟨⟨a, y⟩, hy⟩, haC⟩
    let p := π z.val
    have hep : f p = z.val := congrArg Subtype.val (hLeft z)
    refine ⟨p, ?_, ?_⟩
    · change (f p).im < δ ∧ (f p).re ∈ S i
      rw [hep]
      exact ⟨hyδ, ha⟩
    · intro hp
      have h := hKLow p hp
      rw [hep] at h
      exact hyε.not_ge h

end WP.V5.Local.BorderedSource
