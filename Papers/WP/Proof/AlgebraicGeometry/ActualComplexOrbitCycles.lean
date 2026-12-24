import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitInterior
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexOrbitPeriodic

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
theorem orbit_cycles (hx : x ∈ (P i).coordinates.domain) {U : Set (Model d)} (hU : U ∈ 𝓝 x) :
    ∃ W ∈ 𝓝 (P.orbit ⟨i,x,hx⟩), ∀ (α : ℝ → P.Orbits),
      Continuous α → Periodic α 1 →
      (∀ a, α a ∈ W ∧ ∀ y ∈ U, ∀ hy, P.orbit ⟨i,y,hy⟩ = α a →
        Subsingleton (P.curve i y ⟶ P.curve i y)) →
      ∃ (k : ℕ) (β : ℝ → Model d), 0 < k ∧ Continuous β ∧ Periodic β (k : ℝ) ∧
        ∀ a, β a ∈ U ∧ ∃ hβ, P.orbit ⟨i,β a,hβ⟩ = α a := by
  let _ := orbit_hausdorff R
  obtain ⟨K,hK,hc,ht,hs,he⟩ := isolate_point R hx hU
  let _ := isCompact_iff_compactSpace.mp hc
  let p := fun y : K => P.orbit ⟨i,y.val,hs y.property⟩
  have hp : Continuous p := P.orbit_continuous.comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))
  let L := (Subtype.val : K → Model d) ⁻¹' interior K
  have hL : IsOpen L := isOpen_interior.preimage continuous_subtype_val
  have ho : IsOpen (p '' L) := by
    convert orbit_open R _ isOpen_interior (interior_subset.trans hs) using 1
    ext b
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨_,hy⟩,rfl⟩
    · rintro ⟨y,rfl⟩
      exact ⟨⟨_,interior_subset y.property⟩,y.property,rfl⟩
  have hw := ho.sdiff (hp.isClosedMap _ hL.isClosed_compl)
  have hx' : x ∈ interior K := mem_interior_iff_mem_nhds.mpr hK
  refine ⟨_,hw.mem_nhds ⟨⟨⟨x,interior_subset hx'⟩,hx',rfl⟩,?_⟩,?_⟩
  · rintro ⟨y,hy,hy'⟩
    have h := he _ y.property ((P.orbit_eq _ _).mp hy'.symm)
    exact hy (show y.val ∈ interior K from h.symm ▸ hx')
  intro α ha ht' h
  let s := range α
  have hl : IsLocalHomeomorphOn p (p ⁻¹' s) := by
    apply orbit_interior R hs
    rintro y ⟨a,hα⟩
    refine ⟨?_,(h a).2 y.val (ht y.property) _ hα.symm⟩
    by_contra hn
    exact (h a).1.2 ⟨y,hn,hα.symm⟩
  have cov := IsCoveringMapOn.of_isLocalHomeomorphOn hp hl
  have h₀ : α 0 ∈ range p := image_subset_range _ _ (h 0).1.1
  have hf : (p ⁻¹' {α 0}).Finite := by
    apply (isClosed_singleton.preimage hp).isCompact.finite
    apply IsDiscrete.of_openPartialHomeomorph p (x := α 0)
    · exact subset_rfl
    · intro y hy
      obtain ⟨e,he',he''⟩ := hl y ⟨0,(show p y = α 0 from hy).symm⟩
      exact ⟨e,he',he''.symm⟩
  obtain ⟨k,F,hk,hF,hper,hα⟩ := periodic_finite cov ha ht' (fun a => ⟨a,rfl⟩) h₀ hf
  exact ⟨k,fun a => (F a).val,hk,continuous_subtype_val.comp hF,
    fun a => congrArg Subtype.val (hper a),fun a => ⟨ht (F a).property,_,hα a⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
