import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsClassCount
import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.GoodPantsNativeBorel
import Papers.WP.Proof.Local.SamplingCounting.Primitive

/-! The candidate and competing sides can be counted in the native deck
group. Roots are tested in a fixed dense set inside their actual chambers. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical Pointwise

namespace WP.V5.Stage1.LiteralCutTransplant

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.DeckPathBorel
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap WP.V5.Local.WordGraphBorel
open WP.V5.Local.AxisIntersection WP.V5.Local.SamplingCounting WP.V5.Local.WindowGroup

private theorem measurableSet_exists_waist_root {Ω : Type*} [MeasurableSpace Ω]
    (b : Ω → SurfaceGroup × PSL2) (hb : Measurable b)
    (E : Set (Ω × WaistSideRoot)) (hE : MeasurableSet E)
    (hSame : ∀ x p q, p.val.1 = b x → q.val.1 = b x → waistLiftSide p = waistLiftSide q →
      (x,p) ∈ E → (x,q) ∈ E) :
    MeasurableSet {x | ∃ p : WaistSideRoot, p.val.1 = b x ∧ (x,p) ∈ E} := by
  obtain ⟨D,hDCount,hD⟩ := TopologicalSpace.exists_countable_dense ℍ
  let Valid (z : ℍ) : Set Ω := {x |
    (b x).2 ∈ (b x).1.val.group ∧ IsAxial (b x).2 ∧ z ∉ translatedAxis (b x).1 (b x).2}
  let rooted (z : ℍ) (x : Valid z) : WaistSideRoot := ⟨(b x.val,z),x.property⟩
  let hit (z : ℍ) : Set Ω := Subtype.val '' {x : Valid z | (x.val,rooted z x) ∈ E}
  have hValid (z : ℍ) : MeasurableSet (Valid z) :=
    measurableSet_waistSideRoot.preimage (hb.prodMk measurable_const)
  have hRoot (z : ℍ) : Measurable (rooted z) :=
    ((hb.comp measurable_subtype_coe).prodMk measurable_const).subtype_mk
  have hHit (z : ℍ) : MeasurableSet (hit z) :=
    ((MeasurableEmbedding.subtype_coe (hValid z)).measurableSet_image).2
      (hE.preimage (measurable_subtype_coe.prodMk (hRoot z)))
  have he : {x | ∃ p : WaistSideRoot, p.val.1 = b x ∧ (x,p) ∈ E} = ⋃ z ∈ D, hit z := by
    ext x
    constructor
    · rintro ⟨p,hp,hEx⟩
      have hNon : (waistLiftSide p).Nonempty :=
        ⟨p.val.2,mem_connectedComponentIn p.property.2.2⟩
      obtain ⟨z,hz,hzD⟩ := hD.inter_open_nonempty _ (isOpen_waistLiftSide p) hNon
      have hValidZ : x ∈ Valid z := by
        have hNot := connectedComponentIn_subset _ _ hz
        change (b x).2 ∈ (b x).1.val.group ∧ IsAxial (b x).2 ∧
          z ∉ translatedAxis (b x).1 (b x).2
        rw [← hp]
        exact ⟨p.property.1,p.property.2.1,hNot⟩
      let q := rooted z ⟨x,hValidZ⟩
      have heq : waistLiftSide p = waistLiftSide q := by
        change connectedComponentIn (translatedAxis p.val.1.1 p.val.1.2)ᶜ p.val.2 =
          connectedComponentIn (translatedAxis (b x).1 (b x).2)ᶜ z
        rw [← hp]
        exact connectedComponentIn_eq hz
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨hzD,⟨⟨x,hValidZ⟩,hSame x p q hp rfl heq hEx,rfl⟩⟩⟩
    · intro hx
      obtain ⟨z,hz⟩ := mem_iUnion.mp hx
      obtain ⟨_,hz'⟩ := mem_iUnion.mp hz
      change x ∈ hit z at hz'
      obtain ⟨x₀,hx₀,rfl⟩ := hz'
      exact ⟨rooted z x₀,rfl,hx₀⟩
  rw [he]
  exact MeasurableSet.biUnion hDCount fun z _ => hHit z

private theorem same_side_stabilizer_eq (p q : WaistSideRoot)
    (hGroup : p.val.1.1 = q.val.1.1) (hSide : waistLiftSide p = waistLiftSide q) :
    waistSideStabilizer p = waistSideStabilizer q := by
  change (MulAction.stabilizer (Deck p.val.1.1) (waistLiftSide p)).map p.val.1.1.val.group.subtype =
    (MulAction.stabilizer (Deck q.val.1.1) (waistLiftSide q)).map q.val.1.1.val.group.subtype
  rw [hSide,hGroup]

private theorem same_side_area_eq (p q : WaistSideRoot)
    (hBase : p.val.1 = q.val.1) (hSide : waistLiftSide p = waistLiftSide q) :
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = waistOpenSideArea q.val.1.1 q.val.1.2 q.val.2 := by
  have hAux (p : WaistSideRoot) (y : ℍ) :
      sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y ↔
        ∃ g : PSL2, g ∈ p.val.1.1.val.group ∧ g • y ∈ waistLiftSide p := by
    unfold sameWaistSide
    simp only [clearWaistChord_iff_lift_component _ _ p.property.2.1,waistLiftSide]
  have he : {y | sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y} =
      {y | sameWaistSide q.val.1.1 q.val.1.2 q.val.2 y} := by
    ext y
    change sameWaistSide p.val.1.1 p.val.1.2 p.val.2 y ↔ sameWaistSide q.val.1.1 q.val.1.2 q.val.2 y
    rw [hAux p,hAux q,hSide,congrArg Prod.fst hBase]
  unfold waistOpenSideArea
  rw [he,congrArg Prod.fst hBase]

/-- Area and exact peripheral class count of this literal rooted side. -/
def nativeTwoCuspPantsRoot (p : WaistSideRoot) : Prop :=
  waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 = ENNReal.ofReal (2 * Real.pi) ∧
    hasAtLeastCuspClasses (waistSideGroup p) 2 ∧
    ¬ hasAtLeastCuspClasses (waistSideGroup p) 3

theorem measurableSet_nativeTwoCuspPantsRoot :
    MeasurableSet {p | nativeTwoCuspPantsRoot p} := by
  exact ((measurableSet_singleton _).preimage (measurable_waistOpenSideArea.comp measurable_subtype_coe)).inter
    (measurableSet_waistSide_hasExactCuspCount 2)

private theorem nativeTwoCuspPantsRoot_congr (p q : WaistSideRoot)
    (hBase : p.val.1 = q.val.1) (hSide : waistLiftSide p = waistLiftSide q) :
    nativeTwoCuspPantsRoot p ↔ nativeTwoCuspPantsRoot q := by
  have hg : waistSideGroup p = waistSideGroup q := by
    apply Subtype.ext
    apply states_eq_of_groups_eq
    exact same_side_stabilizer_eq p q (congrArg Prod.fst hBase) hSide
  unfold nativeTwoCuspPantsRoot
  rw [same_side_area_eq p q hBase hSide,hg]

theorem nativeWaistGap_congr_left (p q r : WaistSideRoot)
    (hGroup : p.val.1.1 = q.val.1.1) (hSide : waistLiftSide p = waistLiftSide q) :
    nativeWaistGap p r = nativeWaistGap q r := by
  unfold nativeWaistGap
  rw [hSide,hGroup]

theorem nativeWaistGap_congr_right (p q r : WaistSideRoot)
    (hSide : waistLiftSide q = waistLiftSide r) :
    nativeWaistGap p q = nativeWaistGap p r := by
  unfold nativeWaistGap
  rw [hSide]

theorem nativeWaistTubeCollision_congr (p q : WaistSideRoot)
    (hGroup : p.val.1.1 = q.val.1.1) (hSide : waistLiftSide p = waistLiftSide q) (R : ℝ) :
    nativeWaistTubeCollision p R ↔ nativeWaistTubeCollision q R := by
  unfold nativeWaistTubeCollision
  rw [same_side_stabilizer_eq p q hGroup hSide,hSide,hGroup]

def nativeCandidateWaist (S : ℝ) (p : SurfaceGroup × PSL2) : Prop :=
  IsPrimitiveIn p.1.val.group p.2 ∧ IsAxial p.2 ∧ hasSimpleWaistTrace p.1 p.2 ∧ pslWaistLength p.2 ≤ S

private theorem measurableSet_nativeCandidateWaist (S : ℝ) :
    MeasurableSet {p | nativeCandidateWaist S p} :=
  measurableSet_primitiveRelation.inter ((measurableSet_isAxial.preimage measurable_snd).inter
    (measurableSet_hasSimpleWaistTrace.inter
      (measurableSet_le (measurable_pslWaistLength.comp measurable_snd) measurable_const)))

def nativeTooClose (S R : ℝ) (p : WaistSideRoot) : Prop :=
  ∃ a : PSL2, a ∈ p.val.1.1.val.group ∧ nativeCandidateWaist S (p.val.1.1,a) ∧
    ¬ cuspConjugate p.val.1.1 p.val.1.2 a ∧
      ∃ q : WaistSideRoot, q.val.1 = (p.val.1.1,a) ∧
        nativeTwoCuspPantsRoot q ∧ nativeWaistGap p q ≤ 2 * R

private theorem measurableSet_nativeTooClose (S R : ℝ) : MeasurableSet {p | nativeTooClose S R p} := by
  let Ω := WaistSideRoot × PSL2
  let Γ (p : WaistSideRoot) := p.val.1.1
  let b (s : Ω) := (Γ s.1,s.2)
  have hΓ : Measurable Γ := measurable_fst.fst.comp measurable_subtype_coe
  have hb : Measurable b := (hΓ.comp measurable_fst).prodMk measurable_snd
  let E : Set (Ω × WaistSideRoot) := {s |
    nativeTwoCuspPantsRoot s.2 ∧ nativeWaistGap s.1.1 s.2 ≤ 2 * R}
  have hE : MeasurableSet E := (measurableSet_nativeTwoCuspPantsRoot.preimage measurable_snd).inter
    (measurableSet_le (measurable_nativeWaistGap.comp (measurable_fst.fst.prodMk measurable_snd)) measurable_const)
  have hSide := measurableSet_exists_waist_root b hb E hE (by
    intro x p q hp hq hC h
    exact ⟨(nativeTwoCuspPantsRoot_congr p q (hp.trans hq.symm) hC).mp h.1,
      (nativeWaistGap_congr_right x.1 p q hC) ▸ h.2⟩)
  let F : Set Ω := {s | nativeCandidateWaist S (b s) ∧
    ¬ cuspConjugate (Γ s.1) s.1.val.1.2 s.2 ∧
    ∃ q : WaistSideRoot, q.val.1 = b s ∧ (s,q) ∈ E}
  have hConj : MeasurableSet {s : Ω | ¬ cuspConjugate (Γ s.1) s.1.val.1.2 s.2} :=
    (measurableSet_cuspConjugate.preimage ((hΓ.comp measurable_fst).prodMk
      ((measurable_snd.comp (measurable_fst.comp
        (measurable_subtype_coe.comp measurable_fst))).prodMk measurable_snd))).compl
  have hF : MeasurableSet F :=
    ((measurableSet_nativeCandidateWaist S).preimage hb).inter (hConj.inter hSide)
  exact measurableSet_exists_deck Γ hΓ F hF

/-- Native good-pants event with the same strict gap and original width.
It is defined even before its two-cusp recognition is identified with
the original WP cut identifiers. -/
def nativeGoodPantsEvent (S R : ℝ) (I : Set ℝ) : Set (SurfaceGroup × PSL2) :=
  {p | nativeCandidateWaist S p ∧ pslWaistLength p.2 ∈ I ∧
    ∃ q : WaistSideRoot, q.val.1 = p ∧ nativeTwoCuspPantsRoot q ∧
      ¬ nativeWaistTubeCollision q R ∧ ¬ nativeTooClose S R q}

theorem measurableSet_nativeGoodPantsEvent (S R : ℝ) (I : Set ℝ) (hI : MeasurableSet I) :
    MeasurableSet (nativeGoodPantsEvent S R I) := by
  let Ω := SurfaceGroup × PSL2
  let E : Set (Ω × WaistSideRoot) := {p | nativeTwoCuspPantsRoot p.2 ∧
    ¬ nativeWaistTubeCollision p.2 R ∧ ¬ nativeTooClose S R p.2}
  have hE : MeasurableSet E :=
    (measurableSet_nativeTwoCuspPantsRoot.preimage measurable_snd).inter
      ((measurableSet_native_waist_tube_collision.preimage
        (measurable_snd.prodMk measurable_const)).compl.inter
        ((measurableSet_nativeTooClose S R).preimage measurable_snd).compl)
  have hSide := measurableSet_exists_waist_root id measurable_id E hE (by
    intro x p q hp hq hC h
    have hB := hp.trans hq.symm
    refine ⟨(nativeTwoCuspPantsRoot_congr p q hB hC).mp h.1,
      fun hh => h.2.1 ((nativeWaistTubeCollision_congr p q (congrArg Prod.fst hB) hC R).mpr hh),?_⟩
    rintro ⟨a,ha,hcut,hc,r,hr,ht,hg⟩
    have hBase : p.val.1.1 = q.val.1.1 := congrArg Prod.fst hB
    refine h.2.2 ⟨a,hBase.symm ▸ ha,hBase.symm ▸ hcut,hB.symm ▸ hc,r,?_,ht,?_⟩
    · rwa [hBase]
    · rwa [nativeWaistGap_congr_left p q r hBase hC])
  exact (measurableSet_nativeCandidateWaist S).inter
    ((hI.preimage (measurable_pslWaistLength.comp measurable_snd)).inter hSide)

end WP.V5.Stage1.LiteralCutTransplant
