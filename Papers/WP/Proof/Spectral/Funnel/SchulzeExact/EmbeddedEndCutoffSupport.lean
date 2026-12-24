import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.Homeomorph.Lemmas

/-! The true cutoff support closes in the original quotient inside the
embedded open end, even when the end itself has infinite area. -/

noncomputable section
set_option autoImplicit false

open Set Function Topology

namespace WP.V5.Spectral.SchulzeExact

/-- Agreeing cutoff functions with support in the two actual open
regions restrict their original end homeomorphism to a closed embedding. -/
theorem isClosedEmbedding_of_agreeing_open_end_cutoffs
    {X Y E : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero E]
    (U : Set X) (V : Set Y) (hU : IsOpen U) (hV : IsOpen V)
    (e : U ≃ₜ V) (f : X → E) (g : Y → E)
    (hF : tsupport f ⊆ U) (hG : tsupport g ⊆ V)
    (hEq : ∀ x : U, f x = g (e x)) :
    Topology.IsClosedEmbedding (fun x : tsupport f => ((e ⟨x.val,hF x.property⟩ : V) : Y)) := by
  let p : tsupport f → U := fun x => ⟨x.val,hF x.property⟩
  let q : U → Y := Subtype.val ∘ e
  have hp : IsEmbedding p := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have hq : IsEmbedding q := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hqOpen : IsOpenMap q := hV.isOpenMap_subtype_val.comp e.isOpenMap
  have hSupport :
      (Subtype.val : U → X) ⁻¹' tsupport f = q ⁻¹' tsupport g := by
    unfold tsupport
    rw [hU.isOpenMap_subtype_val.preimage_closure_eq_closure_preimage continuous_subtype_val,
      hqOpen.preimage_closure_eq_closure_preimage hq.continuous]
    congr 1
    ext x
    change f x ≠ 0 ↔ g (e x) ≠ 0
    rw [hEq]
  have hRange : range (q ∘ p) = tsupport g := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact (Set.ext_iff.mp hSupport (p x)).mp x.property
    · intro hy
      let z : V := ⟨y,hG hy⟩
      let x := e.symm z
      have hqx : q x = y := congrArg Subtype.val (e.apply_symm_apply z)
      have hx : (x : X) ∈ tsupport f := (Set.ext_iff.mp hSupport x).mpr (by change q x ∈ tsupport g; rwa [hqx])
      refine ⟨⟨x,hx⟩,?_⟩
      have hpx : p ⟨x,hx⟩ = x := Subtype.ext rfl
      exact (congrArg q hpx).trans hqx
  change IsClosedEmbedding (q ∘ p)
  refine ⟨hq.comp hp,?_⟩
  rw [hRange]
  exact isClosed_closure

end WP.V5.Spectral.SchulzeExact
