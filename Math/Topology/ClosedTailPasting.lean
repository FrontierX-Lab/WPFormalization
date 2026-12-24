import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Topology.Piecewise

noncomputable section
open Set Topology unitInterval

namespace WP.Topology.ClosedTailPasting

variable {X : Type*} [TopologicalSpace X]

/-- Extend a deformation of a closed tail by the identity outside that tail.
Continuity is proved from agreement on its actual boundary, not assumed. -/
def paste (U : Set X) (H : C(I × closure U, X)) (p : I × X) : X := by
  classical
  exact if hp : p.2 ∈ closure U then H (p.1, ⟨p.2, hp⟩) else p.2

theorem paste_of_mem (U : Set X) (H : C(I × closure U, X))
    (t : I) (p : X) (hp : p ∈ closure U) : paste U H (t, p) = H (t, ⟨p, hp⟩) := by
  simp only [paste, dite_eq_left hp]

theorem paste_of_notMem (U : Set X) (H : C(I × closure U, X))
    (hfix : ∀ t : I, ∀ p : closure U, p.val ∉ U → H (t, p) = p.val)
    (t : I) (p : X) (hp : p ∉ U) : paste U H (t, p) = p := by
  by_cases hc : p ∈ closure U
  · rw [paste_of_mem U H t p hc]
    exact hfix t ⟨p, hc⟩ hp
  · simp only [paste, dite_eq_right hc]

theorem continuous_paste (U : Set X) (hU : IsOpen U) (H : C(I × closure U, X))
    (hfix : ∀ t : I, ∀ p : closure U, p.val ∉ U → H (t, p) = p.val) :
    Continuous (paste U H) := by
  have hC : ContinuousOn (paste U H) (Prod.snd ⁻¹' closure U) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have heq : (Prod.snd ⁻¹' closure U).domRestrict (paste U H) =
        fun p => H (p.val.1, ⟨p.val.2, p.property⟩) := by
      funext p
      exact paste_of_mem U H p.val.1 p.val.2 p.property
    rw [heq]
    exact H.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _))
  have hK : ContinuousOn (paste U H) (Prod.snd ⁻¹' Uᶜ) := by
    apply continuous_snd.continuousOn.congr
    intro p hp
    exact paste_of_notMem U H hfix p.1 p.2 hp
  have hc := hC.union_of_isClosed hK (isClosed_closure.preimage continuous_snd)
    (hU.isClosed_compl.preimage continuous_snd)
  have hcover : (Prod.snd ⁻¹' closure U) ∪ (Prod.snd ⁻¹' Uᶜ) = (univ : Set (I × X)) := by
    ext p
    simp only [mem_union, mem_preimage, mem_compl_iff, mem_univ, iff_true]
    by_cases hp : p.2 ∈ U
    · exact Or.inl (subset_closure hp)
    · exact Or.inr hp
  rw [hcover] at hc
  exact continuousOn_univ.mp hc

/-- The closed-set pasting construction as an actual jointly continuous map. -/
def deformation (U : Set X) (hU : IsOpen U) (H : C(I × closure U, X))
    (hfix : ∀ t : I, ∀ p : closure U, p.val ∉ U → H (t, p) = p.val) : C(I × X, X) :=
  ⟨paste U H, continuous_paste U hU H hfix⟩

theorem paste_zero (U : Set X) (H : C(I × closure U, X))
    (hzero : ∀ p : closure U, H (0, p) = p.val) (p : X) : paste U H (0, p) = p := by
  by_cases hp : p ∈ closure U
  · rw [paste_of_mem U H 0 p hp]
    exact hzero ⟨p, hp⟩
  · simp only [paste, dite_eq_right hp]

theorem paste_one_notMem (U : Set X) (H : C(I × closure U, X))
    (hone : ∀ p : closure U, H (1, p) ∉ U) (p : X) : paste U H (1, p) ∉ U := by
  by_cases hp : p ∈ closure U
  · rw [paste_of_mem U H 1 p hp]
    exact hone ⟨p, hp⟩
  · simpa only [paste, dite_eq_right hp] using fun h => hp (subset_closure h)

end WP.Topology.ClosedTailPasting
