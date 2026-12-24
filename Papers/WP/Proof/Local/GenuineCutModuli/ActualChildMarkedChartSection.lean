import Papers.WP.Proof.Local.BorderedWP.AuxiliaryFamily
import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal

/-! Select marked representatives in the actual fixed-length child
quotient using its own finite orbifold charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u v w
open Set Filter MeasureTheory Topology

namespace WP.V5.Local.BorderedWP
open WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.External WP.External.HyperbolicPacking

variable {Γ : CofiniteSurfaceGroup} {n g : ℕ} (P : PeripheralSystem Γ.val n)
  (lengths : Fin n → ℝ) {M : GeometricMarkingGroup P}
  (C : BorderedWP.InversePrecompositionAction P lengths M)

private theorem mixedForgetMarking_surjective : Function.Surjective (BorderedWP.forgetMarking P lengths) := by
  intro a
  refine Quot.inductionOn a fun ρ => ?_
  exact ⟨BorderedWP.toMarkedClass ρ,rfl⟩

private theorem mixedForgetMarking_isQuotientMap : IsQuotientMap (BorderedWP.forgetMarking P lengths) := by
  apply IsQuotientMap.of_comp (f := fun ρ => BorderedWP.toMarkedClass (P := P) ρ)
    continuous_quot_mk (BorderedWP.continuous_forgetMarking P lengths)
  exact isQuotientMap_quot_mk

private def mixedMoveHomeomorph (a : MappingClass P M) : BorderedWP.MarkedClass P lengths ≃ₜ BorderedWP.MarkedClass P lengths where
  toFun := BorderedWP.move P lengths C a
  invFun := BorderedWP.move P lengths C a⁻¹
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

private theorem mixedForgetMarking_move (a : MappingClass P M) (x : BorderedWP.MarkedClass P lengths) :
    BorderedWP.forgetMarking P lengths (BorderedWP.move P lengths C a x) = BorderedWP.forgetMarking P lengths x :=
  ((C.orbit_fibres x (BorderedWP.move P lengths C a x)).2 ⟨a,rfl⟩).symm

include C in
private theorem isOpenMap_mixedForgetMarking : IsOpenMap (BorderedWP.forgetMarking P lengths) := by
  intro U hU
  apply (mixedForgetMarking_isQuotientMap P lengths).isOpen_preimage.mp
  have h : BorderedWP.forgetMarking P lengths ⁻¹' (BorderedWP.forgetMarking P lengths '' U) =
      ⋃ a : MappingClass P M, BorderedWP.move P lengths C a '' U := by
    ext x
    constructor
    · rintro ⟨y,hy,hxy⟩
      obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp hxy
      exact mem_iUnion.mpr ⟨a,y,hy,ha⟩
    · intro hx
      obtain ⟨a,y,hy,rfl⟩ := mem_iUnion.mp hx
      exact ⟨y,hy,(mixedForgetMarking_move P lengths C a y).symm⟩
  rw [h]
  exact isOpen_iUnion fun a => (mixedMoveHomeomorph P lengths C a).isOpenMap _ hU

variable {D : ReferencePants Γ P g} (F : BorderedWP.ClassicalFNCoordinates D lengths)
  {μ : Measure (Moduli P lengths)} (charts : BorderedWP.OrbifoldMeasureCharts P F M C μ)

private theorem chart_translate (i : ℕ) {x y : BorderedWP.MarkedClass P lengths}
    (hx : x ∈ charts.domain i) (hy : y ∈ charts.domain i)
    (hxy : BorderedWP.forgetMarking P lengths x = BorderedWP.forgetMarking P lengths y) :
    ∃ a : BorderedWP.actualStabilizer P lengths C (charts.centre i), BorderedWP.move P lengths C a.val x = y := by
  obtain ⟨a,ha⟩ := (C.orbit_fibres x y).mp hxy
  have haStab : a ∈ BorderedWP.actualStabilizer P lengths C (charts.centre i) := by
    by_contra hn
    exact Set.disjoint_left.mp (charts.separated i a hn) ⟨x,hx,ha⟩ hy
  exact ⟨⟨a,haStab⟩,ha⟩

private theorem chart_fibre_finite (i : ℕ) (q : Moduli P lengths) :
    ((charts.domain i) ∩ (BorderedWP.forgetMarking P lengths ⁻¹' {q})).Finite := by
  rcases Set.eq_empty_or_nonempty (charts.domain i ∩ (BorderedWP.forgetMarking P lengths ⁻¹' {q})) with h | ⟨x,hx⟩
  · rw [h]
    exact Set.finite_empty
  · let _ := charts.stabilizer_finite i
    apply (Set.finite_range (fun a : BorderedWP.actualStabilizer P lengths C (charts.centre i) => BorderedWP.move P lengths C a.val x)).subset
    intro y hy
    have hxy : BorderedWP.forgetMarking P lengths x = BorderedWP.forgetMarking P lengths y := hx.2.trans hy.2.symm
    exact chart_translate P lengths C F charts i hx.1 hy.1 hxy

include charts in
private theorem closed_marking_fibre (q : Moduli P lengths) :
    IsClosed (BorderedWP.forgetMarking P lengths ⁻¹' {q}) := by
  let _ : T1Space (BorderedWP.MarkedClass P lengths) := ⟨fun y => by
    have h : F.chart ⁻¹' {F.chart y} = {y} := by
      ext x
      simpa only [mem_preimage,mem_singleton_iff] using F.chart.injective.eq_iff (a := x) (b := y)
    rw [← h]
    exact isClosed_singleton.preimage F.chart.continuous⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hCover : BorderedWP.forgetMarking P lengths x ∈
      ⋃ i, BorderedWP.forgetMarking P lengths '' charts.domain i := by
    rw [charts.cover]
    exact mem_univ _
  obtain ⟨i,y,hy,he⟩ := mem_iUnion.mp hCover
  obtain ⟨a,ha⟩ := (C.orbit_fibres y x).mp he
  let U := BorderedWP.move P lengths C a '' charts.domain i
  have hU : IsOpen U := (mixedMoveHomeomorph P lengths C a).isOpenMap _ (charts.domain_open i)
  have hxU : x ∈ U := ⟨y,hy,ha⟩
  have hFinite : (U ∩ (BorderedWP.forgetMarking P lengths ⁻¹' {q})).Finite := by
    apply ((chart_fibre_finite P lengths C F charts i q).image (BorderedWP.move P lengths C a)).subset
    rintro z ⟨⟨w,hw,rfl⟩,hz⟩
    exact ⟨w,⟨hw,(mixedForgetMarking_move P lengths C a w).symm.trans hz⟩,rfl⟩
  apply mem_of_superset ((hU.sdiff hFinite.isClosed).mem_nhds ⟨hxU,fun h => hx h.2⟩)
  exact fun z hz h => hz.2 ⟨hz.1,h⟩

include charts in
/-- The genuine fixed-length child moduli is countably separated by its
FN charts and actual finite isotropy. -/
theorem countablySeparated_mixed_moduli_of_charts :
    MeasurableSpace.CountablySeparated (Moduli P lengths) := by
  let _ := F.chart.secondCountableTopology
  have hq : IsOpenQuotientMap (BorderedWP.forgetMarking P lengths) :=
    ⟨mixedForgetMarking_surjective P lengths, BorderedWP.continuous_forgetMarking P lengths, isOpenMap_mixedForgetMarking P lengths C⟩
  let _ := hq.secondCountableTopology
  let _ : T1Space (Moduli P lengths) := ⟨fun q => by
    apply isOpen_compl_iff.mp
    have hEq : BorderedWP.forgetMarking P lengths '' (BorderedWP.forgetMarking P lengths ⁻¹' ({q}ᶜ)) = ({q}ᶜ) :=
      Set.image_preimage_eq _ (mixedForgetMarking_surjective P lengths)
    rw [← hEq]
    exact isOpenMap_mixedForgetMarking P lengths C _ (closed_marking_fibre P lengths C F charts q).isOpen_compl⟩
  infer_instance

include charts in
/-- Choose one marked FN class in each genuine unmarked quotient fibre,
using the first chart admitting that surface and the finite isotropy within
that chart. The section is Borel for the existing unmarked sigma algebra. -/
theorem exists_measurable_mixed_marked_section_of_charts :
    ∃ σ : Moduli P lengths → BorderedWP.MarkedClass P lengths,
      Measurable σ ∧ Function.RightInverse σ (BorderedWP.forgetMarking P lengths) := by
  classical
  let _ : PolishSpace (PositiveFNDomain g n) := (fnPositiveCone_open g n).polishSpace
  let _ : PolishSpace (BorderedWP.MarkedClass P lengths) := F.chart.isClosedEmbedding.polishSpace
  let _ := countablySeparated_mixed_moduli_of_charts P lengths C F charts
  obtain ⟨code,hCode⟩ := exists_measurableEmbedding_real (BorderedWP.MarkedClass P lengths)
  let K (i : ℕ) := charts.domain i ∩
    ⋂ a : BorderedWP.actualStabilizer P lengths C (charts.centre i), {x | code x ≤ code (BorderedWP.move P lengths C a.val x)}
  have hKmeas (i : ℕ) : MeasurableSet (K i) := by
    let _ := charts.stabilizer_finite i
    refine (charts.domain_open i).measurableSet.inter (MeasurableSet.iInter fun a => ?_)
    exact measurableSet_le hCode.measurable (hCode.measurable.comp (C.continuous a.val).measurable)
  have hKinj (i : ℕ) : Set.InjOn (BorderedWP.forgetMarking P lengths) (K i) := by
    intro x hx y hy hEq
    obtain ⟨a,ha⟩ := chart_translate P lengths C F charts i hx.1 hy.1 hEq
    obtain ⟨b,hb⟩ := chart_translate P lengths C F charts i hy.1 hx.1 hEq.symm
    have h₁ := (mem_iInter.mp hx.2) a
    have h₂ := (mem_iInter.mp hy.2) b
    change code x ≤ code (BorderedWP.move P lengths C a.val x) at h₁
    change code y ≤ code (BorderedWP.move P lengths C b.val y) at h₂
    rw [ha] at h₁
    rw [hb] at h₂
    exact hCode.injective (le_antisymm h₁ h₂)
  have hKimage (i : ℕ) : BorderedWP.forgetMarking P lengths '' K i = BorderedWP.forgetMarking P lengths '' charts.domain i := by
    apply subset_antisymm
    · exact Set.image_mono inter_subset_left
    · rintro z ⟨x,hx,rfl⟩
      let _ := charts.stabilizer_finite i
      let _ : Fintype (BorderedWP.actualStabilizer P lengths C (charts.centre i)) := Fintype.ofFinite _
      obtain ⟨a,_,ha⟩ := Finset.exists_min_image Finset.univ
        (fun b : BorderedWP.actualStabilizer P lengths C (charts.centre i) => code (BorderedWP.move P lengths C b.val x)) Finset.univ_nonempty
      let y := BorderedWP.move P lengths C a.val x
      have hy : y ∈ charts.domain i := by
        rw [← charts.invariant i a]
        exact ⟨x,hx,rfl⟩
      refine ⟨y,⟨hy,mem_iInter.mpr (fun b => ?_)⟩,mixedForgetMarking_move P lengths C a.val x⟩
      let _ := C.action
      change code (a.val • x) ≤ code (b.val • (a.val • x))
      have h := ha (b*a) (Finset.mem_univ _)
      change code (a.val • x) ≤ code ((b.val * a.val) • x) at h
      simpa only [mul_smul] using h
  have hImageMeas (i : ℕ) : MeasurableSet (BorderedWP.forgetMarking P lengths '' K i) := by
    rw [hKimage]
    exact charts.image_measurable i
  let E (i : ℕ) := K i \ (BorderedWP.forgetMarking P lengths ⁻¹' (⋃ j : Fin i, BorderedWP.forgetMarking P lengths '' K j.val))
  let S := ⋃ i, E i
  have hSmeas : MeasurableSet S := MeasurableSet.iUnion fun i =>
    (hKmeas i).diff ((BorderedWP.measurable_forgetMarking P lengths) (MeasurableSet.iUnion fun j : Fin i => hImageMeas j.val))
  have hLater {i j : ℕ} (hij : j < i) {x y : BorderedWP.MarkedClass P lengths}
      (hx : x ∈ E i) (hy : y ∈ E j) (hxy : BorderedWP.forgetMarking P lengths x = BorderedWP.forgetMarking P lengths y) : False :=
    hx.2 (mem_iUnion.mpr ⟨⟨j,hij⟩,y,hy.1,hxy.symm⟩)
  let f : S → Moduli P lengths := fun x => BorderedWP.forgetMarking P lengths x.val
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
      have he : z ∈ ⋃ i, BorderedWP.forgetMarking P lengths '' charts.domain i := by
        rw [charts.cover]
        exact mem_univ _
      obtain ⟨i,x,hx,hz⟩ := mem_iUnion.mp he
      have hExists : ∃ j, z ∈ BorderedWP.forgetMarking P lengths '' K j := ⟨i,by
        rw [hKimage]
        exact ⟨x,hx,hz⟩⟩
      let j := Nat.find hExists
      obtain ⟨w,hw,hqw⟩ := Nat.find_spec hExists
      refine ⟨⟨w,mem_iUnion.mpr ⟨j,hw,?_⟩⟩,hqw⟩
      intro hBefore
      obtain ⟨k,hk⟩ := mem_iUnion.mp hBefore
      exact (Nat.find_min hExists k.isLt) (hqw ▸ hk)
  let _ := hSmeas.standardBorel
  have hf : MeasurableEmbedding f :=
    ((BorderedWP.measurable_forgetMarking P lengths).comp measurable_subtype_coe).measurableEmbedding hBij.injective
  let sectionEquiv := Equiv.ofBijective f hBij
  have hInverse : Measurable sectionEquiv.symm := by
    apply hf.measurable_comp_iff.mp
    have h : f ∘ sectionEquiv.symm = id := funext sectionEquiv.apply_symm_apply
    rw [h]
    exact measurable_id
  exact ⟨fun z => (sectionEquiv.symm z).val,measurable_subtype_coe.comp hInverse,sectionEquiv.apply_symm_apply⟩

end WP.V5.Local.BorderedWP
