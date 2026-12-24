import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneOrbitHausdorff

/-! Compact neighbourhoods isolating a chart representative of a marked orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Set Function
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} (R : P.Pairs) {i : Index Y} {x : Model d}

include R in
theorem isolate_point (hx : x ∈ (P i).coordinates.domain)
    {U : Set (Model d)} (hU : U ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ U ∧ K ⊆ (P i).coordinates.domain ∧
      ∀ y ∈ K, Nonempty (P.curve i x ⟶ P.curve i y) → y = x := by
  have ho := (P i).coordinates.isOpen.mem_nhds hx
  obtain ⟨L,⟨hL,hc⟩,hs⟩ := (compact_basis_nhds x).mem_iff.mp ho
  let _ := fibre_finite R hx hc hs
  let S := range (fun a : Fibre R i i x L => a.val.1)
  have hf : S.Finite := Set.finite_range _
  have hm : (S \ {x})ᶜ ∈ 𝓝 x :=
    (hf.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)
  obtain ⟨K,⟨hK,hc'⟩,ht⟩ := (compact_basis_nhds x).mem_iff.mp (inter_mem (inter_mem hL hm) hU)
  refine ⟨K,hK,hc',fun _ hy => (ht hy).2,fun _ hy => hs (ht hy).1.1,?_⟩
  rintro y hy ⟨a⟩
  by_contra h
  exact (ht hy).1.2 ⟨⟨toFibre R hx hs ⟨⟨y,(ht hy).1.1⟩,a⟩,rfl⟩,h⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
