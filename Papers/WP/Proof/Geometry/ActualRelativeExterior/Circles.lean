import Papers.WP.Proof.Geometry.ActualRelativeExterior.Closure
import Mathlib.Topology.Connected.LocallyConnected

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace WP.V5.Stage1.RelativeIncidence
open Set WP.V5.Stage1.SupportRelativeCandidate
open WP.External.ShortLoopStraighteningGeometry

variable {X : Type} [TopologicalSpace X] {U : Set X} {k : ℕ}
    (e : (Fin k × LoopCircle) ≃ₜ frontier U)

lemma indexedCircle_nonempty (i : Fin k) : (indexedCircle e i).Nonempty :=
  ⟨(e (i, Quot.mk loopCircleEndpoint (0 : unitInterval))).val, _, rfl⟩

lemma indexedCircle_subset_frontier (i : Fin k) : indexedCircle e i ⊆ frontier U := by
  rintro p ⟨z, rfl⟩
  exact (e (i, z)).property

lemma indexedCircle_disjoint (i j : Fin k) (hij : i ≠ j) :
    Disjoint (indexedCircle e i) (indexedCircle e j) := by
  apply disjoint_left.mpr
  rintro p ⟨z, hz⟩ ⟨w, hw⟩
  have he : e (i, z) = e (j, w) := Subtype.ext (hz.trans hw.symm)
  exact hij (congrArg (fun t : Fin k × LoopCircle => t.1) (e.injective he))

lemma indexedCircle_injective : Function.Injective (indexedCircle e) := by
  intro i j he
  by_contra hij
  obtain ⟨p, hp⟩ := indexedCircle_nonempty e i
  exact disjoint_left.mp (indexedCircle_disjoint e i j hij) hp (he ▸ hp)

lemma indexedCircle_isCompact (i : Fin k) : IsCompact (indexedCircle e i) :=
  isCompact_range (continuous_subtype_val.comp
    (e.continuous.comp (continuous_const.prodMk continuous_id)))

/-- Once a relative model identifies its actual attaching circle, the
complete finite circle catalogue makes the INDEX unique for that component.
This does not assert distinct components have distinct attaching indices. -/
theorem unique_attachment_of_exists {V : Set X}
    (h : ∃ i, closure V \ V = indexedCircle e i) :
    ∃! i, closure V \ V = indexedCircle e i := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun j hj => indexedCircle_injective e (hj.symm.trans hi)⟩

end WP.V5.Stage1.RelativeIncidence
