import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckCycleFamilyPeriod

/-! Joint lifts near the free locus of an isolated chart representative. -/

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
theorem orbit_family (hx : x ∈ (P i).coordinates.domain) {U : Set (Model d)} (hU : U ∈ 𝓝 x) :
    ∃ V ∈ 𝓝 x, ∃ W ∈ 𝓝 (P.orbit ⟨i,x,hx⟩), ∀ {Z : Type} [TopologicalSpace Z]
      (u : Z → Model d) (α : Z → ℝ → P.Orbits),
      Continuous u → Continuous (uncurry α) → (∀ z, Periodic (α z) 1) →
      (∀ z, u z ∈ V ∧ ∃ hu, P.orbit ⟨i,u z,hu⟩ = α z 0) →
      (∀ z a, α z a ∈ W ∧ ∀ y ∈ U, ∀ hy, P.orbit ⟨i,y,hy⟩ = α z a →
        Subsingleton (P.curve i y ⟶ P.curve i y)) →
      ∃ β : Z → ℝ → Model d, Continuous (uncurry β) ∧ (∀ z, β z 0 = u z) ∧
        (∀ z, ∃ k : ℕ, 0 < k ∧ ∀ᶠ y in 𝓝 z, Periodic (β y) (k : ℝ)) ∧
        ∀ z a, β z a ∈ U ∧ ∃ hβ, P.orbit ⟨i,β z a,hβ⟩ = α z a := by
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
  refine ⟨K,hK,_,hw.mem_nhds ⟨⟨⟨x,interior_subset hx'⟩,hx',rfl⟩,?_⟩,?_⟩
  · rintro ⟨y,hy,hy'⟩
    have h := he _ y.property ((P.orbit_eq _ _).mp hy'.symm)
    exact hy (show y.val ∈ interior K from h.symm ▸ hx')
  intro Z _ u α hu ha ht' h₀ h
  let s := range (uncurry α)
  have hl : IsLocalHomeomorphOn p (p ⁻¹' s) := by
    apply orbit_interior R hs
    rintro y ⟨⟨z,a⟩,hα⟩
    refine ⟨?_,(h z a).2 y.val (ht y.property) _ hα.symm⟩
    by_contra hn
    exact (h z a).1.2 ⟨y,hn,hα.symm⟩
  have cov := IsCoveringMapOn.of_isLocalHomeomorphOn hp hl
  have hf (z : Z) : (p ⁻¹' {α z 0}).Finite := by
    apply (isClosed_singleton.preimage hp).isCompact.finite
    apply IsDiscrete.of_openPartialHomeomorph p (x := α z 0)
    · exact subset_rfl
    · intro y hy
      obtain ⟨e,he',he''⟩ := hl y ⟨(z,0),(show p y = α z 0 from hy).symm⟩
      exact ⟨e,he',he''.symm⟩
  let v : Z → K := fun z => ⟨u z,(h₀ z).1⟩
  have hv : Continuous v := hu.subtype_mk (fun z => (h₀ z).1)
  have he' (z) : p (v z) = α z 0 := (h₀ z).2.choose_spec
  have hs' (z a) : α z a ∈ s := ⟨(z,a),rfl⟩
  obtain ⟨β,hβ,hi,hp'⟩ := periodic_family_lift cov ha hs' hv he'
  refine ⟨fun z a => (β z a).val,continuous_subtype_val.comp hβ,
    fun z => congrArg Subtype.val (hi z),?_,fun z a => ⟨ht (β z a).property,_,hp' z a⟩⟩
  intro z
  obtain ⟨k,hk,hper⟩ := periodic_family_period cov ha hs' ht' hβ hp' z (hf z)
  exact ⟨k,hk,hper.mono fun y hy a => congrArg Subtype.val (hy a)⟩

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
