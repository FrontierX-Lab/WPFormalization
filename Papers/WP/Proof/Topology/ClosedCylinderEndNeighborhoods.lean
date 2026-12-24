import Papers.WP.Proof.Topology.ClosedCylinderEnds

/-! Compact changes preserve the complete ends beyond an actual radius. -/

noncomputable section
set_option autoImplicit false

open Set

namespace WP.Topology

variable {X Y ι : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {K : Set X} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

/-- Every compact set avoids all sufficiently large radii of a closed
cylinder. The subset topology is the original ambient topology. -/
theorem ClosedCylinderEnds.eventually_avoids_compact (S : ClosedCylinderEnds K A) (i : ι)
    (C : Set X) (hC : IsCompact C) :
    ∃ R : ℝ, ∀ x : S.ends i, R ≤ ((S.chart i) x).1.val → x.val ∉ C := by
  let r (x : S.ends i) := ((S.chart i) x).1.val
  have hr : Continuous r := continuous_subtype_val.comp (S.chart i).continuous.fst
  have hc : IsCompact (Subtype.val ⁻¹' C : Set (S.ends i)) :=
    (S.closed i).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  obtain ⟨R,hR⟩ := hc.bddAbove_image hr.continuousOn
  refine ⟨R+1,fun x hx hxC => ?_⟩
  have h := hR (mem_image_of_mem r hxC)
  change r x ≤ R at h
  change R+1 ≤ r x at hx
  linarith

/-- Changing a map on a compact subset of the source leaves every
prescribed sufficiently deep end correspondence intact. -/
theorem ClosedCylinderEnds.transport_after_compact_change (S : ClosedCylinderEnds K A)
    (F H : X → Y) (T : ι → Set Y) (C : Set X) (hC : IsCompact C)
    (hFH : EqOn F H Cᶜ)
    (hF : ∀ i, ∃ R : ℝ, ∀ x : S.ends i, R ≤ ((S.chart i) x).1.val → F x.val ∈ T i) :
    ∀ i, ∃ R : ℝ, ∀ x : S.ends i, R ≤ ((S.chart i) x).1.val → H x.val ∈ T i := by
  intro i
  obtain ⟨a,hA⟩ := hF i
  obtain ⟨b,hB⟩ := S.eventually_avoids_compact i C hC
  refine ⟨max a b,fun x hx => ?_⟩
  rw [← hFH (hB x ((le_max_right a b).trans hx))]
  exact hA x ((le_max_left a b).trans hx)

end WP.Topology
