import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitIsolate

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
theorem separate_free (hx : x ∈ (P i).coordinates.domain)
    (hf : Subsingleton (P.curve i x ⟶ P.curve i x)) :
    ∃ U ∈ 𝓝 x, IsOpen U ∧ ∀ y ∈ U, ∀ z ∈ U,
      Nonempty (P.curve i y ⟶ P.curve i z) → y = z := by
  obtain ⟨K,hK,hc,_,hs,ht⟩ := isolate_point R hx univ_mem
  have hu : Subsingleton (P.Sheets i i x K) := by
    constructor
    rintro ⟨y,a⟩ ⟨z,b⟩
    obtain ⟨y,hy⟩ := y
    obtain ⟨z,hz⟩ := z
    obtain rfl := (ht y hy ⟨a⟩).symm
    obtain rfl := (ht z hz ⟨b⟩).symm
    rw [hf.elim a b]
  have hv := (sheetEquiv R hx hs).surjective.subsingleton
  obtain ⟨U,hU,ho,hx'⟩ := mem_nhds_iff.mp (inter_mem hK (branches_cover R hx hc hs))
  refine ⟨U,ho.mem_nhds hx',ho,?_⟩
  rintro y hy z hz ⟨a⟩
  have hy' := (hU hy).1
  let b := toFibre R (hs hy') hs ⟨⟨y,hy'⟩,𝟙 _⟩
  let c := toFibre R (hs hy') hs ⟨⟨z,(hU hz).1⟩,a⟩
  obtain ⟨u,hu'⟩ := (hU hy).2 b.val b.property
  obtain ⟨v,hv'⟩ := (hU hy).2 c.val c.property
  rw [hv.elim u v] at hu'
  exact congrArg Prod.fst (hu'.trans hv'.symm)

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
