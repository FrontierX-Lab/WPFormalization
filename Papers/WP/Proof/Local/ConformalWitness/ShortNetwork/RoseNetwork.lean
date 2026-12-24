import Papers.WP.Proof.Local.ConformalWitness.ShortNetwork.UnitChord
import Papers.WP.Proof.Local.ConformalWitness.BasedLoops.PairBorel
import Papers.WP.Proof.Critical.ShortConfigurationRecordingEmbedded

/-! The actual two-circle event produces the existing complete metric
EmbeddedNetwork record on the SAME original quotient, with no field assumed. -/

noncomputable section

open Set Topology Metric
open scoped UpperHalfPlane

namespace WP.V5.Local.ConformalWitness.ShortNetwork

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.BasedLoops
open WP.Critical.ShortConfiguration

/-- Exact old fibers control the new arclength parameter, without guessing
that the old Klein parameter was affine arclength. -/
theorem projected_unit_injOn (Gamma : SurfaceGroup) {a : PSL2} {c : ℝ → ℍ} {ell : ℝ}
    (hc : Isometry c) (hend : c ell = a • UpperHalfPlane.I)
    (hR : c '' Icc 0 ell = range (segment a))
    (hf : parameterFibers Gamma selfAllowed a a) :
    InjOn (fun t => projection Gamma (c t)) (Ico 0 ell) := by
  intro s hs t ht he
  obtain ⟨u, hu⟩ := hR.subset ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩
  obtain ⟨v, hv⟩ := hR.subset ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩
  have hp : projectedSegment Gamma a u = projectedSegment Gamma a v := by
    simpa only [projectedSegment, hu, hv] using he
  rcases hf u v hp with h | h | h
  · exact hc.injective (hu.symm.trans ((congrArg (segment a) h).trans hv))
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [segment_one] at hv
    have htl := hc.injective (hv.symm.trans hend.symm)
    exact False.elim ((ne_of_lt ht.2) htl)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp only [segment_one] at hu
    have hsl := hc.injective (hu.symm.trans hend.symm)
    exact False.elim ((ne_of_lt hs.2) hsl)

theorem projected_unit_no_root (Gamma : SurfaceGroup) {a : PSL2} {c : ℝ → ℍ} {ell : ℝ}
    (hc : Isometry c) (hstart : c 0 = UpperHalfPlane.I) (hend : c ell = a • UpperHalfPlane.I)
    (hpos : 0 < ell) (hR : c '' Icc 0 ell = range (segment a))
    (hf : parameterFibers Gamma selfAllowed a a) {t : ℝ} (ht : t ∈ Ioo 0 ell) :
    projection Gamma (c t) ≠ root Gamma := by
  intro he
  have hp : projection Gamma (c t) = projection Gamma (c 0) :=
    he.trans (congrArg (projection Gamma) hstart).symm
  have hz := projected_unit_injOn Gamma hc hend hR hf ⟨ht.1.le, ht.2⟩ ⟨le_rfl, hpos⟩ hp
  exact (ne_of_gt ht.1) hz

theorem projected_unit_no_cross (Gamma : SurfaceGroup)
    {a b : PSL2} {c d : ℝ → ℍ} {ell k : ℝ}
    (hc : Isometry c) (hstart : c 0 = UpperHalfPlane.I) (hend : c ell = a • UpperHalfPlane.I)
    (hR : c '' Icc 0 ell = range (segment a))
    (hD : d '' Icc 0 k = range (segment b))
    (hf : parameterFibers Gamma crossAllowed a b)
    {s t : ℝ} (hs : s ∈ Ioo 0 ell) (ht : t ∈ Ioo 0 k) :
    projection Gamma (c s) ≠ projection Gamma (d t) := by
  intro he
  obtain ⟨u, hu⟩ := hR.subset ⟨s, ⟨hs.1.le, hs.2.le⟩, rfl⟩
  obtain ⟨v, hv⟩ := hD.subset ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
  have hp : projectedSegment Gamma a u = projectedSegment Gamma b v := by
    simpa only [projectedSegment, hu, hv] using he
  have h := hf u v hp
  have huend : u = 0 ∨ u = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using h.1
  rcases huend with rfl | rfl
  · simp only [segment_zero] at hu
    exact (ne_of_gt hs.1) (hc.injective (hu.symm.trans hstart.symm))
  · simp only [segment_one] at hu
    exact (ne_of_lt hs.2) (hc.injective (hu.symm.trans hend.symm))

/-- Every field of the stock actual-network record is proved from the
original chords and their actual unit-speed parametrizations. -/
def networkOfChords (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group) (c : Fin 2 → ℝ → ℍ) (ell : Fin 2 → ℝ)
    (hc : ∀ i, Isometry (c i)) (hstart : ∀ i, c i 0 = UpperHalfPlane.I)
    (hend : ∀ i, c i (ell i) = a i • UpperHalfPlane.I) (hpos : ∀ i, 0 < ell i)
    (hR : ∀ i, c i '' Icc 0 (ell i) = range (segment (a i)))
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) :
    let := nativeMetric Gamma
    EmbeddedNetwork.{0, 0} (OrbitSurface Gamma) := by
  classical
  let := nativeMetric Gamma
  exact
    { vertices := {root Gamma}
      Edge := Fin 2
      start := fun _ => 0
      finish := ell
      curve := fun i t => projection Gamma (c i t)
      interval_pos := hpos
      lipschitz := fun i => by
        simpa only [one_mul, Function.comp_def] using
          (projection_oneLipschitz Gamma).comp (hc i).lipschitzWith
      start_vertex := fun i => Finset.mem_singleton.mpr (congrArg (projection Gamma) (hstart i))
      finish_vertex := fun i => Finset.mem_singleton.mpr
        ((congrArg (projection Gamma) (hend i)).trans
          (projection_smul Gamma ⟨a i, ha i⟩ UpperHalfPlane.I))
      interval_injective := fun i => projected_unit_injOn Gamma (hc i) (hend i) (hR i) (hf i)
      interior_avoids := fun i => Set.disjoint_left.mpr (by
        rintro z ⟨t, ht, rfl⟩ hz
        have he : projection Gamma (c i t) = root Gamma := by
          simpa only [Finset.mem_coe, Finset.mem_singleton] using hz
        exact projected_unit_no_root Gamma (hc i) (hstart i) (hend i) (hpos i) (hR i) (hf i) ht he)
      interiors_disjoint := fun i j hij => by
        have hcases : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
        rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · apply Set.disjoint_left.mpr
          rintro z ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
          exact projected_unit_no_cross Gamma (hc 0) (hstart 0) (hend 0)
            (hR 0) (hR 1) hcross hs ht he.symm
        · apply Set.disjoint_left.mpr
          rintro z ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
          exact projected_unit_no_cross Gamma (hc 0) (hstart 0) (hend 0)
            (hR 0) (hR 1) hcross ht hs he
      vertices_covered := fun p hp => by
        have he : p = root Gamma := Finset.mem_singleton.mp hp
        exact ⟨0, (congrArg (projection Gamma) (hstart 0)).trans he.symm⟩ }

/-- Complete original point-image equality for the constructed network. -/
theorem networkOfChords_support (Gamma : SurfaceGroup) (a : Fin 2 → PSL2)
    (ha : ∀ i, a i ∈ Gamma.val.group) (c : Fin 2 → ℝ → ℍ) (ell : Fin 2 → ℝ)
    (hc : ∀ i, Isometry (c i)) (hstart : ∀ i, c i 0 = UpperHalfPlane.I)
    (hend : ∀ i, c i (ell i) = a i • UpperHalfPlane.I) (hpos : ∀ i, 0 < ell i)
    (hR : ∀ i, c i '' Icc 0 (ell i) = range (segment (a i)))
    (hf : ∀ i, parameterFibers Gamma selfAllowed (a i) (a i))
    (hcross : parameterFibers Gamma crossAllowed (a 0) (a 1)) :
    let := nativeMetric Gamma
    (networkOfChords Gamma a ha c ell hc hstart hend hpos hR hf hcross).support =
      ⋃ i : Fin 2, range (projectedSegment Gamma (a i)) := by
  let := nativeMetric Gamma
  change (⋃ i : Fin 2, (fun t => projection Gamma (c i t)) '' Icc 0 (ell i)) = _
  apply iUnion_congr
  intro i
  calc
    (fun t => projection Gamma (c i t)) '' Icc 0 (ell i) =
        projection Gamma '' (c i '' Icc 0 (ell i)) := by rw [Set.image_image]
    _ = projection Gamma '' range (segment (a i)) := by rw [hR i]
    _ = range (projectedSegment Gamma (a i)) := by exact (Set.range_comp _ _).symm

/-- The same geometric witness produces the stock short network on the SAME
original metric quotient, preserving all generator traces, endpoints and length.
No positive-genus or regular-neighborhood field is assumed or returned. -/
theorem exists_pair_network (Gamma : SurfaceGroup) (n : ℕ) (h : geometricPair Gamma n) :
    let := nativeMetric Gamma
    ∃ a : Fin 2 → PSL2, (∀ i, a i ∈ Gamma.val.group) ∧
      ∃ N : EmbeddedNetwork.{0, 0} (OrbitSurface Gamma), ∃ labels : Fin 2 ≃ N.Edge,
        N.vertices = {root Gamma} ∧ Nat.card N.Edge = 2 ∧
        (∀ i, N.start (labels i) = 0 ∧
          N.finish (labels i) = dist UpperHalfPlane.I (a i • UpperHalfPlane.I) ∧
          N.finish (labels i) ≤ (n : ℝ) ∧
          N.curve (labels i) '' Icc 0 (N.finish (labels i)) = range (projectedSegment Gamma (a i))) ∧
        N.support = ⋃ i : Fin 2, range (projectedSegment Gamma (a i)) ∧
        N.support ⊆ Metric.closedBall (root Gamma) (n : ℝ) := by
  classical
  let := nativeMetric Gamma
  obtain ⟨a, ha, hs0, hs1, hf0, hf1, hcross⟩ := h
  have hs (i : Fin 2) : rootScreen n (a i) := by fin_cases i <;> assumption
  have hf (i : Fin 2) : parameterFibers Gamma selfAllowed (a i) (a i) := by
    fin_cases i <;> assumption
  have hC (i : Fin 2) := exists_unit_chord (selfFibers_mover Gamma (hf i))
  choose c ell hc hstart hend hpos hlen hR using hC
  let N := networkOfChords Gamma a ha c ell hc hstart hend hpos hR hf hcross
  have hSupport := networkOfChords_support Gamma a ha c ell hc hstart hend hpos hR hf hcross
  refine ⟨a, ha, N, Equiv.refl (Fin 2), rfl, by simp [N, networkOfChords], ?_, hSupport, ?_⟩
  · intro i
    refine ⟨rfl, hlen i, ?_, ?_⟩
    · change ell i ≤ (n : ℝ)
      rw [hlen i]
      simpa only [segment_one, dist_comm] using hs i 1
    · change (fun t => projection Gamma (c i t)) '' Icc 0 (ell i) = _
      calc
        (fun t => projection Gamma (c i t)) '' Icc 0 (ell i) =
            projection Gamma '' (c i '' Icc 0 (ell i)) := by rw [Set.image_image]
        _ = projection Gamma '' range (segment (a i)) := by rw [hR i]
        _ = range (projectedSegment Gamma (a i)) := by exact (Set.range_comp _ _).symm
  · rw [hSupport]
    intro z hz
    obtain ⟨i, t, rfl⟩ := mem_iUnion.mp hz
    change orbitDistance Gamma (segment (a i) t) UpperHalfPlane.I ≤ (n : ℝ)
    exact (orbit_le_dist Gamma _ _).trans (hs i t)

end WP.V5.Local.ConformalWitness.ShortNetwork
