import Papers.WP.Proof.Local.AxisIntersection.Intersection
import Papers.WP.Proof.Local.DeckPathBorel.Exists
import Papers.WP.Proof.Local.WordGraphBorel.TranslatedAxis
import Papers.WP.Proof.Local.WordMinimum.Graph
import Papers.WP.Proof.Geometry.ActualFiniteCutKleinConvexity
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.ActualNativeCyclicMetric.ComponentRegion

/-! Joint Borel recognition of which side of an actual waist contains a
second point. The test uses actual deck elements and an actual compact
Klein segment between the two lifts. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.DeckPathBorel WP.V5.Local.AxisIntersection WP.V5.Local.WordGraphBorel
open WP.V5.Local.WordMinimum WP.V5.Stage1 WP.V5.Stage1.CyclicMetric
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicGaussBonnet
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem continuous_waistChord :
    Continuous (fun p : (ℍ × ℍ) × unitInterval => kleinSegment p.1.1 p.1.2 p.2) := by
  have h := continuous_subtype_val.comp (continuous_snd :
    Continuous (Prod.snd : (ℍ × ℍ) × unitInterval → unitInterval))
  exact kleinHomeomorph.symm.continuous.comp
    ((((continuous_const.sub h).smul (continuous_klein.comp continuous_fst.fst)).add
      (h.smul (continuous_klein.comp continuous_fst.snd))).subtype_mk _)

private abbrev WaistPoints := (SurfaceGroup × PSL2) × (ℍ × ℍ)

/-- Every point of the actual geodesic segment avoids every translate of
the designated axis in the given surface group. -/
def clearWaistChord (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ) : Prop :=
  ∀ t : unitInterval, kleinSegment x y t ∉ translatedAxis Γ a

private def deckWaistChordContact : Set (WaistPoints × PSL2) :=
  {p | ∃ t : unitInterval, p.2⁻¹ • kleinSegment p.1.2.1 p.1.2.2 t ∈ axisSet p.1.1.2}

private theorem measurableSet_deckWaistChordContact : MeasurableSet deckWaistChordContact := by
  let T := WaistPoints × PSL2
  let K : Set (T × unitInterval) :=
    {p | p.1.2⁻¹ • kleinSegment p.1.1.2.1 p.1.1.2.2 p.2 ∈ axisSet p.1.1.1.2}
  have h : IsClosed K := isClosed_axisSet_graph.preimage
    (continuous_fst.fst.fst.snd.prodMk
      ((continuous_fst.snd.inv).smul
        (continuous_waistChord.comp (continuous_fst.fst.snd.prodMk continuous_snd))))
  have he : Prod.fst '' K = deckWaistChordContact := by
    ext p
    constructor
    · rintro ⟨⟨q, t⟩, ht, rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨(p, t), ht, rfl⟩
  rw [← he]
  exact (isClosedMap_fst_of_compactSpace _ h).measurableSet

private theorem clearWaistChord_iff_no_deck_contact (p : WaistPoints) :
    clearWaistChord p.1.1 p.1.2 p.2.1 p.2.2 ↔
      ¬∃ g : PSL2, g ∈ p.1.1.val.group ∧ (p, g) ∈ deckWaistChordContact := by
  constructor
  · intro hClear
    rintro ⟨g, hg, t, ht⟩
    exact hClear t (mem_iUnion.mpr ⟨⟨g, hg⟩, _, ht, smul_inv_smul _ _⟩)
  · intro hNone t ht
    obtain ⟨g, z, hz, hEq⟩ := mem_iUnion.mp ht
    apply hNone
    exact ⟨g.val, g.property, t, by rw [← hEq, inv_smul_smul]; exact hz⟩

theorem measurableSet_clearWaistChord :
    MeasurableSet {p : WaistPoints | clearWaistChord p.1.1 p.1.2 p.2.1 p.2.2} := by
  have h := measurableSet_exists_deck (fun p : WaistPoints => p.1.1)
    (measurable_fst.comp measurable_fst) deckWaistChordContact measurableSet_deckWaistChordContact
  have hEq : {p : WaistPoints | clearWaistChord p.1.1 p.1.2 p.2.1 p.2.2} =
      {p : WaistPoints | ∃ g : PSL2, g ∈ p.1.1.val.group ∧ (p, g) ∈ deckWaistChordContact}ᶜ :=
    Set.ext clearWaistChord_iff_no_deck_contact
  rw [hEq]
  exact h.compl

/-- The actual deck translates of the endpoint are existentially quantified
inside the same varying group. -/
def sameWaistSide (Γ : SurfaceGroup) (a : PSL2) (x y : ℍ) : Prop :=
  ∃ g : PSL2, g ∈ Γ.val.group ∧ clearWaistChord Γ a x (g • y)

theorem measurableSet_sameWaistSide :
    MeasurableSet {p : (SurfaceGroup × PSL2) × (ℍ × ℍ) |
      sameWaistSide p.1.1 p.1.2 p.2.1 p.2.2} := by
  exact measurableSet_exists_deck (fun p : WaistPoints => p.1.1)
    (measurable_fst.comp measurable_fst) _
    (measurableSet_clearWaistChord.preimage
      (measurable_fst.fst.prodMk
        (measurable_fst.snd.fst.prodMk (measurable_snd.smul measurable_fst.snd.snd))))


/-- The lifted component has its ordinary PSL meaning without a choice of
a coherent lift. Each actual axial translate is a true Klein line. -/
theorem clearWaistChord_iff_lift_component
    (Γ : SurfaceGroup) (a : PSL2) (ha : IsAxial a) (x y : ℍ) :
    clearWaistChord Γ a x y ↔ y ∈ connectedComponentIn (translatedAxis Γ a)ᶜ x := by
  let U := (translatedAxis Γ a)ᶜ
  constructor
  · intro h
    have hc : Continuous (kleinSegment x y) :=
      (continuous_kleinSegment x).comp (continuous_const.prodMk continuous_id)
    have h0 : x ∈ range (kleinSegment x y) := ⟨0, kleinSegment_zero _ _⟩
    have h1 : y ∈ range (kleinSegment x y) := ⟨1, kleinSegment_one _ _⟩
    have hSub : range (kleinSegment x y) ⊆ U := range_subset_iff.mpr fun t => h t
    exact (isPreconnected_range hc).subset_connectedComponentIn h0 hSub h1
  · intro hy t hCut
    have hx : x ∈ connectedComponentIn U x := mem_connectedComponentIn (by
      by_contra h
      change y ∈ connectedComponentIn U x at hy
      rw [connectedComponentIn_eq_empty h] at hy
      exact hy)
    obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective a
    have hA := (isAxial_mk_iff A).mp ha
    let P := conjugator A hA
    have hAxis : axisSet (QuotientGroup.mk A : PSL2) = range (conjugateAxis P) :=
      axisSet_eq_range _ _ (isometry_hyperbolicAxis A hA) _
        (translationLength_pos A hA) (hyperbolicAxis_translates A hA)
    obtain ⟨γ, hγ⟩ := mem_iUnion.mp hCut
    obtain ⟨B, hB⟩ := QuotientGroup.mk_surjective (γ : PSL2)
    have hAct (z : ℍ) : (γ : PSL2) • z = B • z := by rw [← hB]; rfl
    have hLine : (fun z : ℍ => (γ : PSL2) • z) '' axisSet (QuotientGroup.mk A : PSL2) =
        range (conjugateAxis (B * P)) := by
      rw [hAxis]
      have he (s : ℝ) : (γ : PSL2) • conjugateAxis P s = conjugateAxis (B * P) s := by
        rw [hAct, conjugateAxis, conjugateAxis, mul_smul]
      ext z
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, ht⟩
        exact ⟨t, (he t).symm.trans ht⟩
      · rintro ⟨t, rfl⟩
        exact ⟨conjugateAxis P t, mem_range_self _, he t⟩
    have hFront := (boundaryAxisAffine_zero_iff (B * P) (kleinSegment x y t)).mpr
      (hLine ▸ hγ)
    rw [klein_kleinSegment, cut_affine_combo _ _ _ _ _ (by ring)] at hFront
    have hNo (z : ℍ) (hz : z ∈ connectedComponentIn (translatedAxis Γ (QuotientGroup.mk A : PSL2))ᶜ x) :
        boundaryAxisAffine (B * P) (klein z) ≠ 0 := by
      intro he
      have hzL := (boundaryAxisAffine_zero_iff (B * P) z).mp he
      exact (connectedComponentIn_subset _ _ hz) (mem_iUnion.mpr ⟨γ, hLine.symm ▸ hzL⟩)
    have hSign := same_strict_sign isPreconnected_connectedComponentIn
      (fun z : ℍ => boundaryAxisAffine (B * P) (klein z))
      ((boundaryAxisAffine (B * P)).continuous.comp continuous_klein).continuousOn hNo x y hx hy
    rcases hSign with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have hPos := weighted_pos _ _ (1 - (t : ℝ)) t h₁ h₂
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
      linarith only [hFront, hPos]
    · have hPos := weighted_pos _ _ (1 - (t : ℝ)) t (neg_pos.mpr h₁) (neg_pos.mpr h₂)
        (sub_nonneg.mpr t.property.2) t.property.1 (by ring)
      linarith only [hFront, hPos]

private theorem singleton_wordGraph (Γ : SurfaceGroup) (a : PSL2) (ha : IsAxial a) :
    wordGraph Γ {a} = translatedAxis Γ a := by
  classical
  ext z
  constructor
  · intro hz
    obtain ⟨w, hw⟩ := mem_iUnion.mp hz
    have he : w.val = a := Finset.mem_singleton.mp (Finset.mem_filter.mp w.property).1
    simpa only [he, translatedAxis] using hw
  · intro hz
    let w : axialWords ({a} : Finset PSL2) := ⟨a, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩
    exact mem_iUnion.mpr ⟨w, hz⟩

private theorem singleton_wordTrace (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (ha : IsAxial a) (D : WordRootFamily Γ {a}) :
    cutTrace l.group (wordCatalogue Γ l {a} D) =
      OrbitSurface.projection l.group '' axisSet a := by
  classical
  rw [wordCatalogue_cutTrace]
  ext q
  constructor
  · intro hq
    obtain ⟨w, hw⟩ := mem_iUnion.mp hq
    have he : w.val = a := Finset.mem_singleton.mp (Finset.mem_filter.mp w.property).1
    simpa only [he] using hw
  · intro hq
    let w : axialWords ({a} : Finset PSL2) := ⟨a, Finset.mem_filter.mpr ⟨by simp, ha⟩⟩
    exact mem_iUnion.mpr ⟨w, hq⟩

private theorem clearWaistChord_iff_cutComponent (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (ha : IsAxial a) (D : WordRootFamily Γ {a}) (x y : ℍ) :
    clearWaistChord Γ a x y ↔ y ∈ cutComponent l.group (wordCatalogue Γ l {a} D) x := by
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  let F := wordCatalogue Γ l {a} D
  have hG : upstairsCut l.group F = translatedAxis Γ a :=
    (wordCatalogue_upstairs_eq Γ l {a} D).trans (singleton_wordGraph Γ a ha)
  rw [clearWaistChord_iff_lift_component Γ a ha, ← hG]
  rfl

/-- The Borel test is precisely membership in the original connected
component of the physical complement. A root family is used solely to
identify the single physical trace with the existing convex-cut geometry. -/
theorem sameWaistSide_iff_original_component (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    (a : PSL2) (haΓ : a ∈ Γ.val.group) (ha : IsAxial a) (x y : ℍ) :
    sameWaistSide Γ a x y ↔ OrbitSurface.projection l.group y ∈
      connectedComponentIn (OrbitSurface.projection l.group '' axisSet a)ᶜ
        (OrbitSurface.projection l.group x) := by
  classical
  obtain ⟨D⟩ := exists_wordRootFamily Γ {a} (fun w hw => (Finset.mem_singleton.mp hw).symm ▸ haΓ)
  let := CoherentLift.lift_discrete (Deck Γ) l
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let := CoherentLift.lift_free (Deck Γ) l
  let F := wordCatalogue Γ l {a} D
  let : LocallyPathConnectedSpace (OrbitSurface l.group) :=
    (OrbitSurface.isOpenQuotientMap_projection l.group).isQuotientMap.locallyPathConnectedSpace
  let π := OrbitSurface.projection l.group
  let U := (cutTrace l.group F)ᶜ
  have hU : IsOpen U := (cutTrace_compact l.group F).isClosed.isOpen_compl
  have hPre : π ⁻¹' U = (upstairsCut l.group F)ᶜ := rfl
  have hImg {z : ℍ} (hz : z ∈ cutComponent l.group F x) :
      π z ∈ connectedComponentIn U (π x) := by
    have hConn : IsPreconnected (π '' cutComponent l.group F x) :=
      isPreconnected_connectedComponentIn.image _ (OrbitSurface.continuous_projection l.group).continuousOn
    have hx' : x ∈ cutComponent l.group F x := mem_connectedComponentIn (by
      by_contra hn
      have hz' := hz
      rw [cutComponent, connectedComponentIn_eq_empty hn] at hz'
      exact hz')
    apply hConn.subset_connectedComponentIn (mem_image_of_mem π hx') _ (mem_image_of_mem π hz)
    rintro _ ⟨p, hp, rfl⟩
    change p ∈ π ⁻¹' U
    rw [hPre]
    exact connectedComponentIn_subset _ _ hp
  rw [← singleton_wordTrace Γ l a ha D]
  constructor
  · rintro ⟨g, hg, hClear⟩
    let b := l.equivalence.symm ⟨g, hg⟩
    have hb : (b : SL(2, ℝ)) • y = g • y := by
      rw [← CoherentLift.lift_action (Deck Γ) l b]
      simp only [b, MulEquiv.apply_symm_apply]
    have he : π y = π (g • y) := (OrbitSurface.projection_eq_iff _ _ _).mpr ⟨b, hb⟩
    change π y ∈ connectedComponentIn U (π x)
    rw [he]
    exact hImg ((clearWaistChord_iff_cutComponent Γ l a ha D x (g • y)).mp hClear)
  · intro hy
    let V := connectedComponentIn U (π x)
    have hxV : π x ∈ V := mem_connectedComponentIn (by
      by_contra hn
      have hy' : π y ∈ connectedComponentIn U (π x) := hy
      rw [connectedComponentIn_eq_empty hn] at hy'
      exact hy')
    let : PathConnectedSpace V := isPathConnected_iff_pathConnectedSpace.mp
      ((hU.connectedComponentIn).isConnected_iff_isPathConnected.mp
        ⟨⟨_, hxV⟩, isPreconnected_connectedComponentIn⟩)
    have hY : π y ∈ π '' connectedComponentIn (π ⁻¹' V) x := by
      rw [component_image_eq_region l.group V x hxV]
      exact hy
    obtain ⟨z, hz, he⟩ := hY
    obtain ⟨b, hb⟩ := (OrbitSurface.projection_eq_iff _ _ _).mp he.symm
    have hzCut : z ∈ cutComponent l.group F x := by
      change z ∈ connectedComponentIn (upstairsCut l.group F)ᶜ x
      rw [← hPre]
      exact connectedComponentIn_mono x (preimage_mono (connectedComponentIn_subset _ _)) hz
    have hAct : (l.equivalence b : PSL2) • y = z :=
      (CoherentLift.lift_action (Deck Γ) l b y).trans hb
    refine ⟨(l.equivalence b).val, (l.equivalence b).property, ?_⟩
    rw [hAct]
    exact (clearWaistChord_iff_cutComponent Γ l a ha D x z).mpr hzCut

/-- Closed segment contact with the actual waist after the selected
original deck transformation. -/
def actualDeckWaistChordContact : Set (WaistPoints × PSL2) :=
  deckWaistChordContact

theorem measurableSet_actualDeckWaistChordContact :
    MeasurableSet actualDeckWaistChordContact :=
  measurableSet_deckWaistChordContact

theorem mem_actualDeckWaistChordContact (p : WaistPoints × PSL2) :
    p ∈ actualDeckWaistChordContact ↔
      ∃ t : unitInterval, p.2⁻¹ • kleinSegment p.1.2.1 p.1.2.2 t ∈ axisSet p.1.1.2 := Iff.rfl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
