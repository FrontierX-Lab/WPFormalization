import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitSeparate
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitFootprint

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
theorem orbit_interior {K : Set (Model d)} (hs : K ⊆ (P i).coordinates.domain)
    {s : Set P.Orbits}
    (hr : ∀ y : K, P.orbit ⟨i,y.val,hs y.property⟩ ∈ s →
      y.val ∈ interior K ∧ Subsingleton (P.curve i y.val ⟶ P.curve i y.val)) :
    IsLocalHomeomorphOn (fun y : K => P.orbit ⟨i,y.val,hs y.property⟩)
      ((fun y : K => P.orbit ⟨i,y.val,hs y.property⟩) ⁻¹' s) := by
  rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
  intro z hz
  obtain ⟨hint,hf⟩ := hr z hz
  obtain ⟨U,hU,ho,hu⟩ := separate_free R (hs z.property) hf
  let V := (Subtype.val : K → Model d) ⁻¹' (U ∩ interior K)
  have hv : IsOpen V := (ho.inter isOpen_interior).preimage continuous_subtype_val
  refine ⟨V,hv.mem_nhds ⟨mem_of_mem_nhds hU,hint⟩,
    Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr ⟨?_,?_,?_⟩⟩
  · exact P.orbit_continuous.comp (continuous_sigmaMk.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))
  · intro y w he
    exact Subtype.ext (Subtype.ext (hu y.val.val y.property.1 w.val.val w.property.1
      ((P.orbit_eq _ _).mp he)))
  · intro B hB
    let L := Subtype.val '' B
    let M := Subtype.val '' L
    have hL : IsOpen L := hv.isOpenMap_subtype_val _ hB
    have hm : IsOpen M := by
      obtain ⟨O,hO,h⟩ := isOpen_induced_iff.mp hL
      suffices M = O ∩ interior K by rw [this]; exact hO.inter isOpen_interior
      apply Set.ext
      intro u
      constructor
      · rintro ⟨w,hw,rfl⟩
        refine ⟨show w ∈ Subtype.val ⁻¹' O by rw [h]; exact hw,?_⟩
        obtain ⟨t,_,rfl⟩ := hw
        exact t.property.2
      · rintro ⟨h₁,h₂⟩
        exact ⟨⟨_,interior_subset h₂⟩,by rw [← h]; exact h₁,rfl⟩
    have hM : M ⊆ (P i).coordinates.domain := by
      rintro _ ⟨w,_,rfl⟩
      exact hs w.property
    convert orbit_open R M hm hM using 1
    apply Set.ext
    intro u
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y.val.val,⟨y.val,⟨y,hy,rfl⟩,rfl⟩⟩,rfl⟩
    · rintro ⟨⟨_,w,⟨y,hy,rfl⟩,rfl⟩,rfl⟩
      exact ⟨y,hy,rfl⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
