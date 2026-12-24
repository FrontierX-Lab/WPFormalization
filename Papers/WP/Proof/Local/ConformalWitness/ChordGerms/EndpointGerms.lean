import Papers.WP.Proof.Local.ConformalWitness.ChordGerms.ChordTransport
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.AlternatingWitness

/-! The original incoming tail is a reversed, nonaffine parametrization of
its actual inverse chord, with its true Klein radial point graph. -/

noncomputable section
open Set Topology Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ChordGerms

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

/-- Explicitly the original Klein root, not a freely chosen chart center. -/
theorem klein_root : klein UpperHalfPlane.I = 0 := by
  apply Complex.ext <;> norm_num [klein, kleinDenom, UpperHalfPlane.I]

/-- All original outgoing points have the genuine radial Klein graph. -/
theorem klein_segment (a : PSL2) (t : unitInterval) :
    klein (segment a t) = (t : ℝ) • radialVector a := by
  rw [BasedLoops.segment, klein_kleinSegment, klein_root, smul_zero, zero_add]
  rfl

/-- The inverse chord is nonconstant whenever the original chord is. -/
theorem inverse_mover {a : PSL2} (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    UpperHalfPlane.I ≠ a⁻¹ • UpperHalfPlane.I := by
  intro he
  apply hne
  have h := congrArg (fun z : ℍ => a • z) he
  simpa only [smul_inv_smul] using h.symm

/-- A true homeomorphism of the original compact interval supplies the
inverse-tail graph and reverses both endpoints. No affine guess. -/
theorem exists_inverse_parameter (a : PSL2)
    (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    ∃ theta : unitInterval ≃ₜ unitInterval,
      StrictAnti theta ∧ theta 0 = 1 ∧ theta 1 = 0 ∧
      ∀ t, segment a⁻¹ (theta t) = a⁻¹ • segment a t := by
  let f : unitInterval → ℍ := fun t => a⁻¹ • segment a t
  have hfcont : Continuous f :=
    ((isometry_smul ℍ a⁻¹).continuous).comp
      (continuous_segment.comp (continuous_const.prodMk continuous_id))
  have hfinj : Function.Injective f := (isometry_smul ℍ a⁻¹).injective.comp
    (chord_injective hne)
  have hf : IsEmbedding f := (hfcont.isClosedEmbedding hfinj).isEmbedding
  have hgcont : Continuous (segment a⁻¹) :=
    continuous_segment.comp (continuous_const.prodMk continuous_id)
  have hg : IsEmbedding (segment a⁻¹) :=
    (hgcont.isClosedEmbedding (chord_injective (inverse_mover hne))).isEmbedding
  have hR : range f = range (segment a⁻¹) := by
    exact (Set.range_comp' _ _).trans (inverse_tail_range a)
  let theta := hf.toHomeomorph.trans
    ((Homeomorph.setCongr hR).trans hg.toHomeomorph.symm)
  have hgraph (t : unitInterval) : segment a⁻¹ (theta t) = a⁻¹ • segment a t := by
    exact congrArg Subtype.val
      (hg.toHomeomorph.apply_symm_apply ((Homeomorph.setCongr hR) (hf.toHomeomorph t)))
  have h0 : theta 0 = 1 := by
    apply hg.injective
    rw [hgraph, segment_zero, segment_one]
  have h1 : theta 1 = 0 := by
    apply hg.injective
    rw [hgraph, segment_one, segment_zero, inv_smul_smul]
  have hanti : StrictAnti theta := by
    rcases theta.continuous.strictMono_of_inj_boundedOrder' theta.injective with hmono | hanti
    · have hh := hmono (show (0 : unitInterval) < 1 from zero_lt_one)
      rw [h0, h1] at hh
      exact False.elim (not_lt_of_ge (show (0 : unitInterval) ≤ 1 from bot_le) hh)
    · exact hanti
  exact ⟨theta, hanti, h0, h1, hgraph⟩

/-- The actual incoming tail has the original inverse radial vector, with
positive coefficient away from its terminal root, and the SAME quotient
point throughout. This does not yet isolate a full four-germ root chart. -/
theorem exists_inverse_radial_graph (Gamma : SurfaceGroup) (a : PSL2)
    (ha : a ∈ Gamma.val.group) (hne : UpperHalfPlane.I ≠ a • UpperHalfPlane.I) :
    ∃ theta : unitInterval ≃ₜ unitInterval,
      StrictAnti theta ∧ theta 0 = 1 ∧ theta 1 = 0 ∧
      (∀ t, segment a⁻¹ (theta t) = a⁻¹ • segment a t) ∧
      (∀ t, klein (a⁻¹ • segment a t) = (theta t : ℝ) • radialVector a⁻¹) ∧
      (∀ t < 1, 0 < (theta t : ℝ)) ∧
      ∀ t, projection Gamma (a⁻¹ • segment a t) = projection Gamma (segment a t) := by
  obtain ⟨theta, hanti, h0, h1, hgraph⟩ := exists_inverse_parameter a hne
  refine ⟨theta, hanti, h0, h1, hgraph, ?_, ?_, ?_⟩
  · intro t
    rw [← hgraph, klein_segment]
  · intro t ht
    have hh := hanti ht
    rw [h1] at hh
    exact hh
  · intro t
    exact projection_smul Gamma ⟨a⁻¹, Gamma.val.group.inv_mem ha⟩ (segment a t)

/-- The original simple-circle test identifies exactly its two root parameters. -/
theorem projected_root_parameter (Gamma : SurfaceGroup) {a : PSL2}
    (hf : parameterFibers Gamma selfAllowed a a) {t : unitInterval}
    (ht : projectedSegment Gamma a t = root Gamma) : t = 0 ∨ t = 1 := by
  have he : projectedSegment Gamma a t = projectedSegment Gamma a 0 := by
    simpa only [projectedSegment, segment_zero, root] using ht
  rcases hf t 0 he with h | h | h
  · exact Or.inl h
  · exact Or.inl (congrArg Prod.fst h)
  · exact Or.inr (congrArg Prod.fst h)

/-- One actual native quotient chart isolates exactly the four original
outgoing/inverse-tail germs of the SAME pair. The full-star identity is on
an actual open root neighborhood, not an assumed abstract rotation. -/
theorem exists_root_star_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i)) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma),
      projection Gamma = e ∧ UpperHalfPlane.I ∈ e.source ∧
      ∃ V : Set (OrbitSurface Gamma), IsOpen V ∧ root Gamma ∈ V ∧ V ⊆ e.target ∧
        ∀ x ∈ V, x ∈ (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ↔
          e.symm x ∈ ⋃ i : Fin 2, (range (segment (a i)) ∪ range (segment (a i)⁻¹)) := by
  classical
  let : T2Space (OrbitSurface Gamma) := CompactTopology.native_t2Space Gamma
  obtain ⟨e, hI, hpi⟩ := CompactTopology.projection_isLocalHomeomorph Gamma UpperHalfPlane.I
  have hc (i : Fin 2) : Continuous (segment (a i)) :=
    continuous_segment.comp (continuous_const.prodMk continuous_id)
  have hci (i : Fin 2) : Continuous (fun t : unitInterval => (a i)⁻¹ • segment (a i) t) :=
    ((isometry_smul ℍ (a i)⁻¹).continuous).comp (hc i)
  let bad (i : Fin 2) : Set unitInterval :=
    {t | segment (a i) t ∉ e.source ∧ (a i)⁻¹ • segment (a i) t ∉ e.source}
  have hbad (i : Fin 2) : IsCompact (bad i) := by
    exact (((e.open_source.preimage (hc i)).isClosed_compl).inter
      ((e.open_source.preimage (hci i)).isClosed_compl)).isCompact
  let K : Set (OrbitSurface Gamma) := ⋃ i : Fin 2, projectedSegment Gamma (a i) '' bad i
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun i =>
    ((hbad i).image ((continuous_projection Gamma).comp (hc i))).isClosed)
  have hnK : root Gamma ∉ K := by
    intro hm
    obtain ⟨i, t, ht, he⟩ := mem_iUnion.mp hm
    rcases projected_root_parameter Gamma (hf i) he with rfl | rfl
    · exact ht.1 (by simpa only [segment_zero] using hI)
    · exact ht.2 (by simpa only [segment_one, inv_smul_smul] using hI)
  let V := e.target \ K
  have hV : IsOpen V := IsOpen.sdiff e.open_target hK
  have hroot : root Gamma ∈ V := by
    refine ⟨?_, hnK⟩
    have hh := e.map_source hI
    rwa [← hpi] at hh
  refine ⟨e, hpi, hI, V, hV, hroot, fun _ h => h.1, ?_⟩
  intro x hx
  have hchart : projection Gamma (e.symm x) = x := by
    rw [hpi]
    exact e.right_inv hx.1
  constructor
  · intro hm
    obtain ⟨i, t, ht⟩ := mem_iUnion.mp hm
    have hnot : t ∉ bad i := by
      intro hbt
      exact hx.2 (mem_iUnion.mpr ⟨i, t, hbt, ht⟩)
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    by_cases hs : segment (a i) t ∈ e.source
    · apply Or.inl
      have hleft : e (segment (a i) t) = x := (congrFun hpi _).symm.trans ht
      have hh := e.left_inv hs
      rw [hleft] at hh
      exact ⟨t, hh.symm⟩
    · have htail : (a i)⁻¹ • segment (a i) t ∈ e.source := by
        by_contra hn
        exact hnot ⟨hs, hn⟩
      have hleft : e ((a i)⁻¹ • segment (a i) t) = x := by
        rw [← hpi]
        exact (projection_smul Gamma ⟨(a i)⁻¹, Gamma.val.group.inv_mem (ha i)⟩ _).trans ht
      have hh := e.left_inv htail
      rw [hleft] at hh
      apply Or.inr
      exact (inverse_tail_range (a i)).subset ⟨segment (a i) t, mem_range_self t, hh.symm⟩
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    apply mem_iUnion.mpr
    refine ⟨i, ?_⟩
    rcases hi with ⟨t, ht⟩ | hi
    · exact ⟨t, (congrArg (projection Gamma) ht).trans hchart⟩
    · obtain ⟨w, ⟨t, rfl⟩, hw⟩ := (inverse_tail_range (a i)).symm.subset hi
      refine ⟨t, ?_⟩
      exact (projection_smul Gamma ⟨(a i)⁻¹, Gamma.val.group.inv_mem (ha i)⟩ _).symm.trans
        ((congrArg (projection Gamma) hw).trans hchart)

/-- The native root chart displays the actual support as precisely the four
straight radial Klein segments, on the SAME original open neighborhood. -/
theorem exists_root_radial_chart (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group)
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i)) :
    ∃ e : OpenPartialHomeomorph ℍ (OrbitSurface Gamma),
      projection Gamma = e ∧ e.symm (root Gamma) = UpperHalfPlane.I ∧
      ∃ V : Set (OrbitSurface Gamma), IsOpen V ∧ root Gamma ∈ V ∧ V ⊆ e.target ∧
        ∀ x ∈ V, x ∈ (⋃ i : Fin 2, range (projectedSegment Gamma (a i))) ↔
          ∃ i : Fin 2, ∃ t : unitInterval,
            klein (e.symm x) = (t : ℝ) • radialVector (a i) ∨
            klein (e.symm x) = (t : ℝ) • radialVector (a i)⁻¹ := by
  obtain ⟨e, hpi, hI, V, hV, hroot, hVT, hstar⟩ := exists_root_star_chart Gamma a ha hf
  have hrootgraph : e.symm (root Gamma) = UpperHalfPlane.I := by
    have hh := e.left_inv hI
    rwa [← hpi] at hh
  refine ⟨e, hpi, hrootgraph, V, hV, hroot, hVT, ?_⟩
  intro x hx
  rw [hstar x hx]
  constructor
  · intro hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    rcases hi with ⟨t, ht⟩ | ⟨t, ht⟩
    · exact ⟨i, t, Or.inl ((congrArg klein ht).symm.trans (klein_segment (a i) t))⟩
    · exact ⟨i, t, Or.inr ((congrArg klein ht).symm.trans (klein_segment (a i)⁻¹ t))⟩
  · rintro ⟨i, t, ht | ht⟩
    · apply mem_iUnion.mpr
      exact ⟨i, Or.inl ⟨t, klein_injective ((klein_segment (a i) t).trans ht.symm)⟩⟩
    · apply mem_iUnion.mpr
      exact ⟨i, Or.inr ⟨t, klein_injective ((klein_segment (a i)⁻¹ t).trans ht.symm)⟩⟩

end WP.V5.Local.ConformalWitness.ChordGerms
