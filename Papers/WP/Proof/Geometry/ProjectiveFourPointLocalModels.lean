import Papers.WP.Proof.Geometry.ProjectiveFourPointProper
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section
namespace WP.Geometry.ProjectiveNodal

open Matrix OnePoint Set Topology

abbrev StableNodeDomain := {z : ℂ × ℂ // z.1 * z.2 ≠ 1}

def stableAffine (z : StableNodeDomain) : StablePatch := ⟨affineTotal z.val, z.property⟩

theorem stableAffine_isOpenEmbedding : IsOpenEmbedding stableAffine := by
  have hd : IsOpen {z : ℂ × ℂ | z.1*z.2 ≠ 1} :=
    isOpen_ne.preimage (continuous_fst.mul continuous_snd)
  have hf := affineTotal_isOpenEmbedding.comp hd.isOpenEmbedding_subtypeVal
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (hf.continuous.subtype_mk _) ?_ (hf.isOpenMap.codRestrict (fun z => z.property))
  intro z w h
  exact hf.injective (congrArg (fun p : StablePatch => p.val) h)

/-- An actual open xy=t chart in the one common total space at each of the three nodes. -/
def globalNodeChart (i : Fin 3) (z : StableNodeDomain) : FourPointTotal :=
  includePatch i (stableAffine z)

theorem globalNodeChart_isOpenEmbedding (i : Fin 3) : IsOpenEmbedding (globalNodeChart i) :=
  (includePatch_isOpenEmbedding i).comp stableAffine_isOpenEmbedding

theorem globalNodeChart_parameter (i : Fin 3) (z : StableNodeDomain) :
    fourPointParameter (globalNodeChart i z) = basePatch i ⟨z.val.1*z.val.2, z.property⟩ := rfl

theorem globalNodeChart_fiber_iff (i : Fin 3) (z : StableNodeDomain) (u : StableBase) :
    fourPointParameter (globalNodeChart i z) = basePatch i u ↔ z.val.1*z.val.2 = u.val := by
  rw [globalNodeChart_parameter, (basePatch_isOpenEmbedding i).injective.eq_iff, Subtype.ext_iff]

theorem globalNodeChart_origin (i : Fin 3) :
    globalNodeChart i ⟨(0, 0), by norm_num⟩ = boundaryFiberMap i node := by
  apply congrArg (includePatch i)
  apply Subtype.ext
  exact affineTotal_origin

theorem global_node_mem_chart (i : Fin 3) : boundaryFiberMap i node ∈ range (globalNodeChart i) :=
  ⟨⟨(0, 0), by norm_num⟩, globalNodeChart_origin i⟩

/-- On each actual left component, the global markings and node give precisely three points. -/
theorem global_left_special_points (i : Fin 3) (x : PLine) :
    (boundaryFiberMap i (leftComponent x) = boundaryFiberMap i node ∨
      ∃ a : Fin 4, boundaryFiberMap i (leftComponent x) = fourPointSection a (boundaryPoint i)) ↔
      x ∈ range componentSpecialPoints := by
  simp only [boundary_sections, (boundaryFiberMap_isEmbedding i).injective.eq_iff]
  have he : (∃ a : Fin 4, leftComponent x = mark 0 (boundaryRelabel i a)) ↔
      ∃ a : Fin 4, leftComponent x = mark 0 a := by
    constructor
    · rintro ⟨a, ha⟩; exact ⟨boundaryRelabel i a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(boundaryRelabel i).symm a, by rwa [(boundaryRelabel i).apply_symm_apply]⟩
  rw [he]
  exact left_special_points x

theorem global_right_special_points (i : Fin 3) (x : PLine) :
    (boundaryFiberMap i (rightComponent x) = boundaryFiberMap i node ∨
      ∃ a : Fin 4, boundaryFiberMap i (rightComponent x) = fourPointSection a (boundaryPoint i)) ↔
      x ∈ range componentSpecialPoints := by
  simp only [boundary_sections, (boundaryFiberMap_isEmbedding i).injective.eq_iff]
  have he : (∃ a : Fin 4, rightComponent x = mark 0 (boundaryRelabel i a)) ↔
      ∃ a : Fin 4, rightComponent x = mark 0 a := by
    constructor
    · rintro ⟨a, ha⟩; exact ⟨boundaryRelabel i a, ha⟩
    · rintro ⟨a, ha⟩
      exact ⟨(boundaryRelabel i).symm a, by rwa [(boundaryRelabel i).apply_symm_apply]⟩
  rw [he]
  exact right_special_points x

theorem fourPointSection_smooth (u : SmoothBase) (a : Fin 4) :
    fourPointSection a (u.val : PLine) =
      commonSmoothGlobal (u, ProjectiveQuadruple.canonical u a) := by
  calc
    _ = includePatch 0 (patchMark 0 u.val u.property.2 a) :=
      fourPointSection_basePatch a 0 ⟨u.val, u.property.2⟩
    _ = _ := congrArg (includePatch 0) (commonEmbedding_section 0 u a).symm

def globalMarkedFiber (b : PLine) :
    Fin 4 ↪ {p : FourPointTotal // fourPointParameter p = b} where
  toFun a := ⟨fourPointSection a b, fourPointParameter_section a b⟩
  inj' _ _ h := fourPointSection_injective b (congrArg Subtype.val h)

def globalSmoothConfiguration (u : SmoothBase) : ProjectiveQuadruple.Configuration ℂ :=
  (globalMarkedFiber (u.val : PLine)).trans
    (smoothGlobalFiberHomeomorph u).symm.toEquiv.toEmbedding

theorem globalSmoothConfiguration_eq_canonical (u : SmoothBase) :
    globalSmoothConfiguration u = ProjectiveQuadruple.canonical u := by
  apply Function.Embedding.ext
  intro a
  apply (smoothGlobalFiberHomeomorph u).injective
  change (smoothGlobalFiberHomeomorph u) ((smoothGlobalFiberHomeomorph u).symm
    (globalMarkedFiber (u.val : PLine) a)) = _
  rw [(smoothGlobalFiberHomeomorph u).apply_symm_apply]
  apply Subtype.ext
  exact fourPointSection_smooth u a

/-- The same earlier actual PGL₂ orbit cross-ratio is the global smooth base parameter. -/
theorem globalSmoothConfiguration_crossRatio (u : SmoothBase) :
    ProjectiveQuadruple.crossRatio (globalSmoothConfiguration u) = u := by
  rw [globalSmoothConfiguration_eq_canonical, ProjectiveQuadruple.crossRatio_canonical]

theorem fourPointSection_isClosedEmbedding (a : Fin 4) :
    IsClosedEmbedding (fourPointSection a) := by
  apply (continuous_fourPointSection a).isClosedEmbedding
  intro b c h
  have he := congrArg fourPointParameter h
  simpa only [fourPointParameter_section] using he

theorem fourPointSections_disjoint (a b : Fin 4) (hab : a ≠ b) :
    Disjoint (range (fourPointSection a)) (range (fourPointSection b)) := by
  rw [Set.disjoint_left]
  rintro p ⟨u, rfl⟩ ⟨v, h⟩
  have hv := congrArg fourPointParameter h
  simp only [fourPointParameter_section] at hv
  subst v
  exact hab ((fourPointSection_injective u h).symm)

theorem global_nodes_injective : Function.Injective (fun i => boundaryFiberMap i node) := by
  intro i j h
  apply boundaryPoint_injective
  simpa only [parameter_boundaryFiberMap] using congrArg fourPointParameter h

theorem fourPointSection_avoids_all_nodes (a : Fin 4) (b : PLine) (i : Fin 3) :
    fourPointSection a b ≠ boundaryFiberMap i node := by
  intro h
  have hb := congrArg fourPointParameter h
  simp only [fourPointParameter_section, parameter_boundaryFiberMap] at hb
  subst b
  exact boundary_sections_avoid_node i a h

instance : MeasurableSpace FourPointTotal := borel FourPointTotal
instance : BorelSpace FourPointTotal := ⟨rfl⟩
instance : MeasurableSpace PLine := borel PLine
instance : BorelSpace PLine := ⟨rfl⟩

theorem fourPointParameter_measurable : Measurable fourPointParameter :=
  continuous_fourPointParameter.measurable

theorem fourPointSection_measurable (a : Fin 4) : Measurable (fourPointSection a) :=
  (continuous_fourPointSection a).measurable

end WP.Geometry.ProjectiveNodal
