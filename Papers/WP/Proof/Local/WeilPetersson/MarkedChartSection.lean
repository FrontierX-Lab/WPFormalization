import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup

/-! A Borel marked section of the original unmarked WP source, obtained
from its finite orbifold charts and their common marking action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u v w
open Set Filter MeasureTheory Topology

namespace WP.V5.Local.WPSource
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.External WP.External.HyperbolicPacking

variable {Γ : CofiniteSurfaceGroup} {n g : ℕ} (P : PeripheralSystem Γ.val n)
  {M : GeometricMarkingGroup P} (C : InversePrecompositionAction P M)

private theorem forgetMarking_surjective : Function.Surjective (forgetMarking P) := by
  intro a
  refine Quot.inductionOn a fun ρ => ?_
  exact ⟨toMarkedClass ρ,rfl⟩

private theorem forgetMarking_isQuotientMap : IsQuotientMap (forgetMarking P) := by
  apply IsQuotientMap.of_comp (f := fun ρ => toMarkedClass (P := P) ρ)
    continuous_quot_mk (continuous_forgetMarking P)
  exact isQuotientMap_quot_mk

private def moveHomeomorph (a : MappingClass P M) : MarkedClass P ≃ₜ MarkedClass P where
  toFun := move P C a
  invFun := move P C a⁻¹
  left_inv := fun x => by
    let _ := C.action
    change a⁻¹ • (a • x) = x
    simp
  right_inv := fun x => by
    let _ := C.action
    change a • (a⁻¹ • x) = x
    simp
  continuous_toFun := C.continuous a
  continuous_invFun := C.continuous a⁻¹

private theorem forgetMarking_move (a : MappingClass P M) (x : MarkedClass P) :
    forgetMarking P (move P C a x) = forgetMarking P x :=
  ((C.orbit_fibres x (move P C a x)).2 ⟨a,rfl⟩).symm

include C in
private theorem isOpenMap_forgetMarking : IsOpenMap (forgetMarking P) := by
  intro U hU
  apply (forgetMarking_isQuotientMap P).isOpen_preimage.mp
  have h : forgetMarking P ⁻¹' (forgetMarking P '' U) =
      ⋃ a : MappingClass P M, move P C a '' U := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp hxy
      exact mem_iUnion.mpr ⟨a,y,hy,ha⟩
    · intro hx
      obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact ⟨y,hy,(forgetMarking_move P C a y).symm⟩
  rw [h]
  exact isOpen_iUnion fun a => (moveHomeomorph P C a).isOpenMap _ hU

variable {D : ReferencePants Γ P g} (F : ClassicalFNCoordinates D)
  {X : Type v} [MeasurableSpace X] (e : UnmarkedClass P ≃ᵐ X) {μ : Measure X}
  (charts : OrbifoldMeasureCharts P F M C e μ)

private theorem chart_translate (i : ℕ) {x y : MarkedClass P}
    (hx : x ∈ charts.domain i) (hy : y ∈ charts.domain i)
    (hxy : forgetMarking P x = forgetMarking P y) :
    ∃ a : actualStabilizer P C (charts.centre i), move P C a.val x = y := by
  obtain ⟨a,ha⟩ := (C.orbit_fibres x y).mp hxy
  have haStab : a ∈ actualStabilizer P C (charts.centre i) := by
    by_contra hn
    exact Set.disjoint_left.mp (charts.separated i a hn) ⟨x,hx,ha⟩ hy
  exact ⟨⟨a,haStab⟩,ha⟩

private theorem chart_fibre_finite (i : ℕ) (q : UnmarkedClass P) :
    ((charts.domain i) ∩ (forgetMarking P ⁻¹' {q})).Finite := by
  rcases Set.eq_empty_or_nonempty (charts.domain i ∩ (forgetMarking P ⁻¹' {q})) with h | ⟨x,hx⟩
  · rw [h]
    exact Set.finite_empty
  · let _ := charts.stabilizer_finite i
    apply (Set.finite_range (fun a : actualStabilizer P C (charts.centre i) => move P C a.val x)).subset
    intro y hy
    have hxy : forgetMarking P x = forgetMarking P y := hx.2.trans hy.2.symm
    exact chart_translate P C F e charts i hx.1 hy.1 hxy

include charts in
private theorem closed_marking_fibre (q : UnmarkedClass P) :
    IsClosed (forgetMarking P ⁻¹' {q}) := by
  let _ : T1Space (MarkedClass P) := ⟨fun y => by
    have h : F.chart ⁻¹' {F.chart y} = {y} := by
      ext x
      simpa only [mem_preimage,mem_singleton_iff] using F.chart.injective.eq_iff (a := x) (b := y)
    rw [← h]
    exact isClosed_singleton.preimage F.chart.continuous⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hCover : e (forgetMarking P x) ∈ ⋃ i, quotientToModuli P e '' charts.domain i := by
    rw [charts.cover]
    exact mem_univ _
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hCover
  obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp (e.injective he)
  let U := move P C a '' charts.domain i
  have hU : IsOpen U := (moveHomeomorph P C a).isOpenMap _ (charts.domain_open i)
  have hxU : x ∈ U := ⟨y,hy,ha⟩
  have hFinite : (U ∩ (forgetMarking P ⁻¹' {q})).Finite := by
    apply ((chart_fibre_finite P C F e charts i q).image (move P C a)).subset
    rintro z ⟨⟨w,hw,rfl⟩,hz⟩
    exact ⟨w,⟨hw,(forgetMarking_move P C a w).symm.trans hz⟩,rfl⟩
  apply mem_of_superset ((hU.sdiff hFinite.isClosed).mem_nhds ⟨hxU,fun h => hx h.2⟩)
  exact fun z hz h => hz.2 ⟨hz.1,h⟩

include charts in
/-- The genuine unmarked cusped WP moduli is countably separated from the
same source's FN coordinates and finite isotropy charts. -/
theorem countablySeparated_unmarked_of_charts :
    MeasurableSpace.CountablySeparated (UnmarkedClass P) := by
  let _ := F.chart.secondCountableTopology
  have hq : IsOpenQuotientMap (forgetMarking P) :=
    ⟨forgetMarking_surjective P, continuous_forgetMarking P, isOpenMap_forgetMarking P C⟩
  let _ := hq.secondCountableTopology
  let _ : T1Space (UnmarkedClass P) := ⟨fun q => by
    apply isOpen_compl_iff.mp
    have hEq : forgetMarking P '' (forgetMarking P ⁻¹' ({q}ᶜ)) = ({q}ᶜ) :=
      Set.image_preimage_eq _ (forgetMarking_surjective P)
    rw [← hEq]
    exact isOpenMap_forgetMarking P C _ (closed_marking_fibre P C F e charts q).isOpen_compl⟩
  infer_instance

include charts in
/-- Choose one marked FN class in each genuine unmarked quotient fibre,
using the first chart admitting that surface and the finite isotropy within
that chart. The section is Borel for the existing unmarked sigma algebra. -/
theorem exists_measurable_marked_section_of_charts :
    ∃ σ : UnmarkedClass P → MarkedClass P,
      Measurable σ ∧ Function.RightInverse σ (forgetMarking P) := by
  classical
  let _ : PolishSpace (PositiveFNDomain g n) := (fnPositiveCone_open g n).polishSpace
  let _ : PolishSpace (MarkedClass P) := F.chart.isClosedEmbedding.polishSpace
  let _ := countablySeparated_unmarked_of_charts P C F e charts
  obtain ⟨code,hCode⟩ := exists_measurableEmbedding_real (MarkedClass P)
  let K (i : ℕ) := charts.domain i ∩
    ⋂ a : actualStabilizer P C (charts.centre i), {x | code x ≤ code (move P C a.val x)}
  have hKmeas (i : ℕ) : MeasurableSet (K i) := by
    let _ := charts.stabilizer_finite i
    refine (charts.domain_open i).measurableSet.inter (MeasurableSet.iInter fun a => ?_)
    exact measurableSet_le hCode.measurable (hCode.measurable.comp (C.continuous a.val).measurable)
  have hKinj (i : ℕ) : Set.InjOn (forgetMarking P) (K i) := by
    intro x hx y hy hEq
    obtain ⟨a,ha⟩ := chart_translate P C F e charts i hx.1 hy.1 hEq
    obtain ⟨b,hb⟩ := chart_translate P C F e charts i hy.1 hx.1 hEq.symm
    have h₁ := (mem_iInter.mp hx.2) a
    have h₂ := (mem_iInter.mp hy.2) b
    change code x ≤ code (move P C a.val x) at h₁
    change code y ≤ code (move P C b.val y) at h₂
    rw [ha] at h₁
    rw [hb] at h₂
    exact hCode.injective (le_antisymm h₁ h₂)
  have hKimage (i : ℕ) : forgetMarking P '' K i = forgetMarking P '' charts.domain i := by
    apply subset_antisymm
    · exact Set.image_mono inter_subset_left
    · rintro z ⟨x,hx,rfl⟩
      let _ := charts.stabilizer_finite i
      let _ : Fintype (actualStabilizer P C (charts.centre i)) := Fintype.ofFinite _
      obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
        (fun b : actualStabilizer P C (charts.centre i) => code (move P C b.val x)) Finset.univ_nonempty
      let y := move P C a.val x
      have hy : y ∈ charts.domain i := by
        rw [← charts.invariant i a]
        exact ⟨x,hx,rfl⟩
      refine ⟨y,⟨hy,mem_iInter.mpr (fun b => ?_)⟩,forgetMarking_move P C a.val x⟩
      let _ := C.action
      change code (a.val • x) ≤ code (b.val • (a.val • x))
      have h := ha (b*a) (Finset.mem_univ _)
      change code (a.val • x) ≤ code ((b.val * a.val) • x) at h
      simpa only [mul_smul] using h
  have hImageMeas (i : ℕ) : MeasurableSet (forgetMarking P '' K i) := by
    rw [hKimage]
    have hEq : forgetMarking P '' charts.domain i =
        e ⁻¹' (quotientToModuli P e '' charts.domain i) := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x,hx,rfl⟩
      · rintro ⟨x,hx,hEq⟩
        exact ⟨x,hx,e.injective hEq⟩
    rw [hEq]
    exact e.measurable (charts.image_measurable i)
  let E (i : ℕ) := K i \ (forgetMarking P ⁻¹' (⋃ j : Fin i, forgetMarking P '' K j.val))
  let S := ⋃ i, E i
  have hSmeas : MeasurableSet S := MeasurableSet.iUnion fun i =>
    (hKmeas i).diff ((measurable_forgetMarking P) (MeasurableSet.iUnion fun j : Fin i => hImageMeas j.val))
  have hLater {i j : ℕ} (hij : j < i) {x y : MarkedClass P}
      (hx : x ∈ E i) (hy : y ∈ E j) (hxy : forgetMarking P x = forgetMarking P y) : False :=
    hx.2 (mem_iUnion.mpr ⟨⟨j,hij⟩,y,hy.1,hxy.symm⟩)
  let f : S → UnmarkedClass P := fun x => forgetMarking P x.val
  have hBij : Function.Bijective f := by
    refine ⟨?_,?_⟩
    · intro x y hEq
      obtain ⟨i,hi⟩ := mem_iUnion.mp x.property
      obtain ⟨j,hj⟩ := mem_iUnion.mp y.property
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hLater h hj hi hEq.symm).elim
      · exact Subtype.ext (hKinj i hi.1 hj.1 hEq)
      · exact (hLater h hi hj hEq).elim
    · intro z
      have he : e z ∈ ⋃ i, quotientToModuli P e '' charts.domain i := by
        rw [charts.cover]
        exact mem_univ _
      obtain ⟨i,x,hx,hz⟩ := mem_iUnion.mp he
      have hExists : ∃ j, z ∈ forgetMarking P '' K j := ⟨i,by
        rw [hKimage]
        exact ⟨x,hx,e.injective hz⟩⟩
      let j := Nat.find hExists
      obtain ⟨w,hw,hqw⟩ := Nat.find_spec hExists
      refine ⟨⟨w,mem_iUnion.mpr ⟨j,hw,?_⟩⟩,hqw⟩
      intro hBefore
      obtain ⟨k,hk⟩ := mem_iUnion.mp hBefore
      exact (Nat.find_min hExists k.isLt) (hqw ▸ hk)
  let _ := hSmeas.standardBorel
  have hf : MeasurableEmbedding f :=
    ((measurable_forgetMarking P).comp measurable_subtype_coe).measurableEmbedding hBij.injective
  let L := Equiv.ofBijective f hBij
  have hInverse : Measurable L.symm := by
    apply hf.measurable_comp_iff.mp
    have h : f ∘ L.symm = id := funext L.apply_symm_apply
    rw [h]
    exact measurable_id
  exact ⟨fun z => (L.symm z).val,measurable_subtype_coe.comp hInverse,L.apply_symm_apply⟩

/-- Apply the chart section to the very same moduli point drawn from the
original Weil–Petersson source. -/
theorem ClassicalWPTypeSource.exists_measurable_marked_section
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (S : ClassicalWPTypeSource B g n hs) :
    ∃ σ : G.Moduli g n (fun _ => 0) → MarkedClass S.referencePeripheral,
      Measurable σ ∧ Function.RightInverse σ S.q := by
  let action := actualInversePrecompositionAction S.referencePeripheral S.markingGroup
  have hAction : S.markingAction = action :=
    InversePrecompositionAction.eq_actual S.referencePeripheral S.markingGroup S.markingAction
  have charts : OrbifoldMeasureCharts S.referencePeripheral S.fn S.markingGroup action
      S.moduli (G.wpMeasure g n (fun _ => 0)) := hAction ▸ S.charts
  obtain ⟨σ, hσ, hRight⟩ :=
    exists_measurable_marked_section_of_charts S.referencePeripheral action S.fn S.moduli charts
  refine ⟨σ ∘ S.moduli.symm,hσ.comp S.moduli.symm.measurable,?_⟩
  intro x
  change S.moduli (forgetMarking S.referencePeripheral (σ (S.moduli.symm x))) = x
  rw [hRight,S.moduli.apply_symm_apply]

/-- The original moduli map identifies two representations exactly when their
deck images are conjugate with the oriented cusp labels preserved. -/
theorem ClassicalWPTypeSource.q_rep_eq_iff_labelledImageEquivalent
    {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}
    (S : ClassicalWPTypeSource B g n hs) (ρ σ : MarkedRepresentation S.referencePeripheral) :
    S.q (toMarkedClass ρ) = S.q (toMarkedClass σ) ↔
      LabelledImageEquivalent S.referencePeripheral ρ σ := by
  rw [ClassicalWPTypeSource.q_rep, ClassicalWPTypeSource.q_rep, S.moduli.injective.eq_iff]
  exact toUnmarkedClass_eq_iff_labelledImageEquivalent S.referencePeripheral ρ σ

end WP.V5.Local.WPSource
