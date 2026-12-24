import Papers.WP.Proof.Geometry.ProjectiveFourPointSections

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology

theorem coe_smooth_ne_boundary (u : SmoothBase) (i : Fin 3) :
    (u.val : PLine) ≠ boundaryPoint i := by
  fin_cases i
  · exact fun h => u.property.1 (OnePoint.coe_injective h)
  · exact fun h => u.property.2 (OnePoint.coe_injective h)
  · exact OnePoint.coe_ne_infty _

/-- The common smooth part is a single open subspace of the glued total space. -/
def commonSmoothGlobal (z : CommonSmooth) : FourPointTotal := includePatch 0 (commonEmbedding 0 z)

theorem commonSmoothGlobal_isOpenEmbedding : IsOpenEmbedding commonSmoothGlobal :=
  (includePatch_isOpenEmbedding 0).comp (commonEmbedding_isOpenEmbedding 0)

theorem commonSmoothGlobal_in_any_patch (i : Fin 3) (z : CommonSmooth) :
    commonSmoothGlobal z = includePatch i (commonEmbedding i z) := includePatch_overlap 0 i z

@[simp] theorem parameter_commonSmoothGlobal (z : CommonSmooth) :
    fourPointParameter (commonSmoothGlobal z) = (z.1.val : PLine) := patchBase_commonEmbedding 0 z

theorem smooth_fiber_surjective (u : SmoothBase) (p : FourPointTotal)
    (hp : fourPointParameter p = (u.val : PLine)) :
    ∃ x : PLine, commonSmoothGlobal (u, x) = p := by
  obtain ⟨i, q, rfl⟩ := includePatch_cover p
  have hq : parameter q.val ≠ 0 := by
    intro hq
    have hb := (patchBase_eq_boundary_iff i i q).mpr ⟨rfl, hq⟩
    exact coe_smooth_ne_boundary u i (hp.symm.trans hb)
  have hm : q ∈ range (commonEmbedding i) := by
    rw [commonEmbedding_range]
    exact hq
  obtain ⟨z, hz⟩ := hm
  have he : z.1 = u := by
    apply Subtype.ext
    apply OnePoint.coe_injective
    rw [← patchBase_commonEmbedding i z, hz]
    exact hp
  refine ⟨z.2, ?_⟩
  rw [commonSmoothGlobal_in_any_patch i, ← he]
  exact congrArg (includePatch i) hz

def smoothGlobalFiberMap (u : SmoothBase) (x : PLine) : FourPointTotal := commonSmoothGlobal (u, x)

theorem smoothGlobalFiberMap_isEmbedding (u : SmoothBase) : IsEmbedding (smoothGlobalFiberMap u) :=
  commonSmoothGlobal_isOpenEmbedding.isEmbedding.comp (isEmbedding_prodMkRight u)

theorem smoothGlobalFiberMap_range (u : SmoothBase) :
    range (smoothGlobalFiberMap u) = fourPointParameter ⁻¹' {(u.val : PLine)} := by
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact parameter_commonSmoothGlobal (u, x)
  · exact smooth_fiber_surjective u p

/-- Every nonboundary global fiber is the actual projective line, including its marked points. -/
def smoothGlobalFiberHomeomorph (u : SmoothBase) :
    PLine ≃ₜ {p : FourPointTotal // fourPointParameter p = (u.val : PLine)} :=
  (smoothGlobalFiberMap_isEmbedding u).toHomeomorph.trans
    (Homeomorph.setCongr (smoothGlobalFiberMap_range u))

theorem fourPointParameter_surjective : Function.Surjective fourPointParameter := by
  intro b
  exact ⟨fourPointSection 0 b, fourPointParameter_section 0 b⟩

/-- The four sections on each global nodal fiber are exactly the required relabeled old markings. -/
theorem boundary_sections (i : Fin 3) (a : Fin 4) :
    fourPointSection a (boundaryPoint i) = boundaryFiberMap i (mark 0 (boundaryRelabel i a)) := by
  have hb : basePatch i ⟨0, by norm_num⟩ = boundaryPoint i :=
    (basePatch_eq_boundary_iff i i _).mpr ⟨rfl, rfl⟩
  rw [← hb, fourPointSection_basePatch]
  rfl

theorem boundary_sections_avoid_node (i : Fin 3) (a : Fin 4) :
    fourPointSection a (boundaryPoint i) ≠ boundaryFiberMap i node := by
  rw [boundary_sections]
  exact fun h => mark_zero_ne_node _ ((boundaryFiberMap_isEmbedding i).injective h)

def boundaryLeftLabels : Fin 3 → Finset (Fin 4) := ![{0,2}, {0,1}, {1,2}]

theorem boundary_section_on_left_iff (i : Fin 3) (a : Fin 4) :
    fourPointSection a (boundaryPoint i) ∈ range (boundaryFiberMap i ∘ leftComponent) ↔
      a ∈ boundaryLeftLabels i := by
  rw [boundary_sections]
  have he : boundaryFiberMap i (mark 0 (boundaryRelabel i a)) ∈
      range (boundaryFiberMap i ∘ leftComponent) ↔
        mark 0 (boundaryRelabel i a) ∈ range leftComponent := by
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x, (boundaryFiberMap_isEmbedding i).injective hx⟩
    · rintro ⟨x, hx⟩
      exact ⟨x, congrArg (boundaryFiberMap i) hx⟩
  rw [he, mark_zero_on_left_iff]
  fin_cases i <;> fin_cases a <;> decide

theorem global_fiber_compact (b : PLine) :
    CompactSpace {p : FourPointTotal // fourPointParameter p = b} := by
  cases b using OnePoint.rec with
  | infty => exact (boundaryFiberHomeomorph 2).compactSpace
  | coe u =>
    by_cases h0 : u = 0
    · subst u; exact (boundaryFiberHomeomorph 0).compactSpace
    by_cases h1 : u = 1
    · subst u; exact (boundaryFiberHomeomorph 1).compactSpace
    exact (smoothGlobalFiberHomeomorph ⟨u, h0, h1⟩).compactSpace

end WP.Geometry.ProjectiveNodal
