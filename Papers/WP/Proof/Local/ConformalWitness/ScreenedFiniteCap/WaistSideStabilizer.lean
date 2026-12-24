import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistComponent
import Papers.WP.Proof.Local.AxisIntersection.Axial
import Papers.WP.Proof.Local.BallBorel.ClassicalTopology

/-! The deck stabilizer of the actual lifted side of a waist in the same
varying group. Both its whole subgroup and its Chabauty measurability are
derived from the actual same-component test. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory Topology TopologicalSpace
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.WordGraphBorel WP.V5.Local.DeckPathBorel WP.V5.Local.AxisIntersection

/-- An actual axial deck element with an actual lift of a point off the waist. -/
abbrev WaistSideRoot := {p : (SurfaceGroup × PSL2) × ℍ |
  p.1.2 ∈ p.1.1.val.group ∧ IsAxial p.1.2 ∧ p.2 ∉ translatedAxis p.1.1 p.1.2}

theorem measurableSet_waistSideRoot :
    MeasurableSet {p : (SurfaceGroup × PSL2) × ℍ |
      p.1.2 ∈ p.1.1.val.group ∧ IsAxial p.1.2 ∧ p.2 ∉ translatedAxis p.1.1 p.1.2} :=
  (measurableSet_deckMembership.preimage measurable_fst).inter
    ((measurableSet_isAxial.preimage measurable_fst.snd).inter measurableSet_translatedAxis.compl)

theorem translatedAxis_image_eq (Γ : SurfaceGroup) (a : PSL2) (g : Deck Γ) :
    (fun z : ℍ => (g : PSL2) • z) '' translatedAxis Γ a = translatedAxis Γ a := by
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨g * b, y, hy, by simp only [Subgroup.coe_mul, mul_smul]⟩
  · intro z hz
    obtain ⟨b, y, hy, rfl⟩ := mem_iUnion.mp hz
    refine ⟨((g⁻¹ * b : Deck Γ) : PSL2) • y, mem_iUnion.mpr ⟨g⁻¹ * b, y, hy, rfl⟩, ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, smul_inv_smul]

/-- The actual lift of the marked complement component. -/
def waistLiftSide (p : WaistSideRoot) : Set ℍ :=
  connectedComponentIn (translatedAxis p.val.1.1 p.val.1.2)ᶜ p.val.2

/-- Its setwise stabilizer inside its original group. -/
def waistSideStabilizer (p : WaistSideRoot) : Subgroup PSL2 :=
  (MulAction.stabilizer (Deck p.val.1.1) (waistLiftSide p)).map p.val.1.1.val.group.subtype

theorem waistSideStabilizer_le (p : WaistSideRoot) : waistSideStabilizer p ≤ p.val.1.1.val.group := by
  rintro _ ⟨b, _, rfl⟩
  exact b.property

theorem mem_waistSideStabilizer_iff (p : WaistSideRoot) (g : PSL2) :
    g ∈ waistSideStabilizer p ↔ g ∈ p.val.1.1.val.group ∧
      clearWaistChord p.val.1.1 p.val.1.2 p.val.2 (g • p.val.2) := by
  let Γ := p.val.1.1
  let a := p.val.1.2
  let x := p.val.2
  let U := (translatedAxis Γ a)ᶜ
  have hx : x ∈ U := p.property.2.2
  have hMove (b : Deck Γ) :
      b • waistLiftSide p = connectedComponentIn U ((b : PSL2) • x) := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul (b : PSL2)
    have hT : e '' translatedAxis Γ a = translatedAxis Γ a := translatedAxis_image_eq Γ a b
    have hU : e '' U = U := by
      change e '' (translatedAxis Γ a)ᶜ = (translatedAxis Γ a)ᶜ
      rw [e.image_compl, hT]
    have h := e.image_connectedComponentIn hx
    rw [hU] at h
    exact h
  rw [clearWaistChord_iff_lift_component Γ a p.property.2.1]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have he : b • waistLiftSide p = waistLiftSide p := hb
    rw [hMove b] at he
    have hBx : (b : PSL2) • x ∈ U := by
      rw [← (show (Homeomorph.smul (b : PSL2)) '' U = U from by
        change (Homeomorph.smul (b : PSL2)) '' (translatedAxis Γ a)ᶜ = _
        rw [(Homeomorph.smul (b : PSL2)).image_compl]
        exact congrArg Set.compl (translatedAxis_image_eq Γ a b))]
      exact mem_image_of_mem _ hx
    refine ⟨b.property, ?_⟩
    change (b : PSL2) • x ∈ waistLiftSide p
    rw [← he]
    exact mem_connectedComponentIn hBx
  · rintro ⟨hg, hMem⟩
    let b : Deck Γ := ⟨g, hg⟩
    refine ⟨b, ?_, rfl⟩
    change b • waistLiftSide p = waistLiftSide p
    rw [hMove b]
    exact (connectedComponentIn_eq hMem).symm

/-- The actual deck stabilizer, with the inherited discreteness and
torsion-freeness, in the same native Chabauty surface space. -/
def waistSideGroup (p : WaistSideRoot) : SurfaceGroup := by
  let H := waistSideStabilizer p
  let Γ := p.val.1.1
  let : DiscreteTopology H :=
    DiscreteTopology.of_subset Γ.property.1 (waistSideStabilizer_le p)
  have hTF : TorsionFree H := by
    intro a n hn he
    let i : H →* Deck Γ := Subgroup.inclusion (waistSideStabilizer_le p)
    apply (Subgroup.inclusion_injective (waistSideStabilizer_le p))
    rw [map_one]
    apply Γ.property.2 (i a) n hn
    rw [← map_pow, he, map_one]
  exact ⟨⟨{ toSubgroup := H, isClosed' := Subgroup.isClosed_of_discreteTopology }⟩,
    (show DiscreteTopology H from inferInstance), hTF⟩

private theorem measurable_waistSideGroup_hit (U : Set PSL2) (hU : MeasurableSet U) :
    MeasurableSet ((fun p : WaistSideRoot => (waistSideGroup p).val) ⁻¹' hit U) := by
  let A : Set (WaistSideRoot × PSL2) :=
    {r | clearWaistChord r.1.val.1.1 r.1.val.1.2 r.1.val.2 (r.2 • r.1.val.2) ∧ r.2 ∈ U}
  have hSrc : Measurable (fun r : WaistSideRoot × PSL2 => r.1.val) :=
    measurable_subtype_coe.comp measurable_fst
  have hMap : Measurable (fun r : WaistSideRoot × PSL2 =>
      (r.1.val.1, (r.1.val.2, r.2 • r.1.val.2))) := by
    exact (measurable_fst.comp hSrc).prodMk ((measurable_snd.comp hSrc).prodMk
      (measurable_snd.smul (measurable_snd.comp hSrc)))
  have hA : MeasurableSet A :=
    (measurableSet_clearWaistChord.preimage hMap).inter (hU.preimage measurable_snd)
  have hDeck := measurableSet_exists_deck (fun p : WaistSideRoot => p.val.1.1)
    (measurable_fst.fst.comp measurable_subtype_coe) A hA
  have he : (fun p : WaistSideRoot => (waistSideGroup p).val) ⁻¹' hit U =
      {p : WaistSideRoot | ∃ g : PSL2, g ∈ p.val.1.1.val.group ∧ (p, g) ∈ A} := by
    ext p
    change ((waistSideStabilizer p : Set PSL2) ∩ U).Nonempty ↔ _
    constructor
    · rintro ⟨g, hg, hu⟩
      obtain ⟨hΓ, hClear⟩ := (mem_waistSideStabilizer_iff p g).mp hg
      exact ⟨g, hΓ, hClear, hu⟩
    · rintro ⟨g, hg, hClear, hu⟩
      exact ⟨g, (mem_waistSideStabilizer_iff p g).mpr ⟨hg, hClear⟩, hu⟩
  rw [he]
  exact hDeck

/-- Joint Borel reconstruction of the actual (complete) side group. -/
theorem measurable_waistSideGroup : Measurable waistSideGroup := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hb : (inferInstance : MeasurableSpace SubgroupState) =
      MeasurableSpace.generateFrom chabautySubbasis := borel_eq_generateFrom_of_subbasis rfl
  let mSource : MeasurableSpace WaistSideRoot := inferInstance
  have h : @Measurable WaistSideRoot SubgroupState mSource
      (MeasurableSpace.generateFrom chabautySubbasis) (fun p => (waistSideGroup p).val) := by
    apply measurable_generateFrom
    rintro S (⟨U, hU, rfl⟩ | ⟨K, hK, rfl⟩)
    · exact measurable_waistSideGroup_hit U hU.measurableSet
    · have he : miss K = (hit K)ᶜ := by
        ext q
        change Disjoint (q.group : Set PSL2) K ↔ ¬((q.group : Set PSL2) ∩ K).Nonempty
        constructor
        · intro hd hh
          obtain ⟨g, hg, hK⟩ := hh
          exact Set.disjoint_left.mp hd hg hK
        · intro hn
          exact Set.disjoint_left.mpr fun g hg hK => hn ⟨g, hg, hK⟩
      rw [he, preimage_compl]
      exact (measurable_waistSideGroup_hit K hK.isClosed.measurableSet).compl
  exact ((Eq.mp (congrArg (fun m : MeasurableSpace SubgroupState =>
    @Measurable WaistSideRoot SubgroupState mSource m (fun p => (waistSideGroup p).val)) hb.symm) h)
    : Measurable (fun p : WaistSideRoot => (waistSideGroup p).val)).subtype_mk

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
