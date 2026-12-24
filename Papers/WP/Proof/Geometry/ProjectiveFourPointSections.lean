import Papers.WP.Proof.Geometry.ProjectiveFourPointGluing

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology Filter
open OnePointMobiusTopology
open scoped Topology

abbrev StableBase := {u : ℂ // u ≠ 1}

def basePatch (i : Fin 3) (u : StableBase) : PLine := boundaryPointHomeomorph i (u.val : PLine)

theorem basePatch_isOpenEmbedding (i : Fin 3) : IsOpenEmbedding (basePatch i) :=
  (boundaryPointHomeomorph i).isOpenEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.comp isOpen_ne.isOpenEmbedding_subtypeVal)

theorem basePatch_cover (b : PLine) : ∃ i u, basePatch i u = b := by
  cases b using OnePoint.rec with
  | infty => exact ⟨2, ⟨0, by norm_num⟩, reciprocal_zero⟩
  | coe z =>
    by_cases hz : z = 1
    · subst z
      exact ⟨1, ⟨0, by norm_num⟩, by change ((1-0 : ℂ) : PLine) = _; simp⟩
    · exact ⟨0, ⟨z, hz⟩, rfl⟩

theorem basePatch_eq_boundary_iff (i j : Fin 3) (u : StableBase) :
    basePatch j u = boundaryPoint i ↔ j = i ∧ u.val = 0 :=
  patchBase_eq_boundary_iff i j (patchMark j u.val u.property 0)

def smoothSection (u : SmoothBase) (a : Fin 4) : SmoothPatch :=
  ⟨sectionMap a u.val, u.property⟩

theorem smoothTrivialization_section (u : SmoothBase) (a : Fin 4) :
    smoothTrivialization (smoothSection u a) = (u, ProjectiveQuadruple.canonical u a) := by
  fin_cases a <;> rfl

theorem normalized_section (i : Fin 3) (u : SmoothBase) (a : Fin 4) :
    normalizedSmoothHomeomorph i (smoothSection u (boundaryRelabel i a)) =
      (boundaryBaseHomeomorph i u, ProjectiveQuadruple.canonical (boundaryBaseHomeomorph i u) a) := by
  change (boundaryBaseHomeomorph i (smoothTrivialization (smoothSection u (boundaryRelabel i a))).1,
    boundaryPointHomeomorph i (smoothTrivialization (smoothSection u (boundaryRelabel i a))).2) = _
  rw [smoothTrivialization_section]
  apply Prod.ext
  · rfl
  change boundaryPointHomeomorph i (ProjectiveQuadruple.canonical u (boundaryRelabel i a)) =
    ProjectiveQuadruple.canonical (boundaryBaseHomeomorph i u) a
  fin_cases i
  · fin_cases a <;> rfl
  · fin_cases a
    · rfl
    · change ((1-1 : ℂ) : PLine) = ((0 : ℂ) : PLine)
      simp
    · change ((1-0 : ℂ) : PLine) = ((1 : ℂ) : PLine)
      simp
    · rfl
  · fin_cases a
    · exact reciprocal_zero
    · exact reciprocal_infty
    · change reciprocal ((1 : ℂ) : PLine) = ((1 : ℂ) : PLine)
      rw [reciprocal_coe 1 (by norm_num)]
      simp
    · exact reciprocal_coe u.val u.property.1

theorem commonEmbedding_section (i : Fin 3) (u : SmoothBase) (a : Fin 4) :
    commonEmbedding i
      (boundaryBaseHomeomorph i u, ProjectiveQuadruple.canonical (boundaryBaseHomeomorph i u) a) =
      patchMark i u.val u.property.2 a := by
  rw [← normalized_section i u a]
  change smoothInclusion ((normalizedSmoothHomeomorph i).symm
    (normalizedSmoothHomeomorph i (smoothSection u (boundaryRelabel i a)))) = _
  rw [(normalizedSmoothHomeomorph i).symm_apply_apply]
  rfl

/-- All four actual marked sections agree in the common gluing quotient. -/
theorem patchMarks_compatible (i j : Fin 3) (u v : StableBase)
    (hbase : basePatch i u = basePatch j v) (a : Fin 4) :
    includePatch i (patchMark i u.val u.property a) =
      includePatch j (patchMark j v.val v.property a) := by
  by_cases hij : i = j
  · subst j
    have huv := (basePatch_isOpenEmbedding i).injective hbase
    subst v
    rfl
  · have hu : u.val ≠ 0 := by
      intro hu
      have hbu := (basePatch_eq_boundary_iff i i u).mpr ⟨rfl, hu⟩
      exact hij ((basePatch_eq_boundary_iff i j v).mp (hbase.symm.trans hbu)).1.symm
    have hv : v.val ≠ 0 := by
      intro hv
      have hbv := (basePatch_eq_boundary_iff j j v).mpr ⟨rfl, hv⟩
      exact hij ((basePatch_eq_boundary_iff j i u).mp (hbase.trans hbv)).1
    let us : SmoothBase := ⟨u.val, hu, u.property⟩
    let vs : SmoothBase := ⟨v.val, hv, v.property⟩
    have hn : boundaryBaseHomeomorph i us = boundaryBaseHomeomorph j vs := by
      apply Subtype.ext
      apply OnePoint.coe_injective
      rw [boundaryBaseHomeomorph_coe, boundaryBaseHomeomorph_coe]
      exact hbase
    rw [← commonEmbedding_section i us a, ← commonEmbedding_section j vs a, hn]
    exact includePatch_overlap i j _

/-- One global section, defined using an actual base patch and proved independent of that choice. -/
def fourPointSection (a : Fin 4) (b : PLine) : FourPointTotal :=
  let i := Classical.choose (basePatch_cover b)
  let u := Classical.choose (Classical.choose_spec (basePatch_cover b))
  includePatch i (patchMark i u.val u.property a)

theorem fourPointSection_basePatch (a : Fin 4) (i : Fin 3) (u : StableBase) :
    fourPointSection a (basePatch i u) = includePatch i (patchMark i u.val u.property a) := by
  unfold fourPointSection
  exact patchMarks_compatible _ _ _ _
    (Classical.choose_spec (Classical.choose_spec (basePatch_cover (basePatch i u)))) a

theorem fourPointParameter_section (a : Fin 4) (b : PLine) :
    fourPointParameter (fourPointSection a b) = b := by
  obtain ⟨i, u, rfl⟩ := basePatch_cover b
  rw [fourPointSection_basePatch]
  rfl

theorem fourPointSection_injective (b : PLine) : Function.Injective (fun a => fourPointSection a b) := by
  obtain ⟨i, u, rfl⟩ := basePatch_cover b
  intro a a' h
  change fourPointSection a (basePatch i u) = fourPointSection a' (basePatch i u) at h
  rw [fourPointSection_basePatch, fourPointSection_basePatch] at h
  exact patchMark_injective i u.val u.property ((includePatch_isOpenEmbedding i).injective h)

theorem continuous_patchMark (i : Fin 3) (a : Fin 4) :
    Continuous (fun u : StableBase => patchMark i u.val u.property a) :=
  ((continuous_sectionMap (boundaryRelabel i a)).comp continuous_subtype_val).subtype_mk _

theorem continuous_fourPointSection (a : Fin 4) : Continuous (fourPointSection a) := by
  apply continuous_iff_continuousAt.mpr
  intro b
  obtain ⟨i, u, rfl⟩ := basePatch_cover b
  have hc : Continuous (fourPointSection a ∘ basePatch i) := by
    have he : fourPointSection a ∘ basePatch i =
        fun u : StableBase => includePatch i (patchMark i u.val u.property a) :=
      funext (fourPointSection_basePatch a i)
    rw [he]
    exact (includePatch_isOpenEmbedding i).continuous.comp (continuous_patchMark i a)
  exact (basePatch_isOpenEmbedding i).continuousAt_iff.mp hc.continuousAt

end WP.Geometry.ProjectiveNodal
