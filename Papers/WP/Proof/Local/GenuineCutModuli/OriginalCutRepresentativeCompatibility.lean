import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCutTransportGroup
import Papers.WP.Proof.Local.CutTree.Regions
import Mathlib.Topology.Homeomorph.Lemmas

/-! Replacing an ordered primitive by its original signed representative
keeps its oriented stabilizer in the same ambient marking group. The
literal open cut also identifies the exact lifted deck stabilizers. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree

variable {R : CofiniteSurfaceGroup} {n r : ℕ} {P : PeripheralSystem R.val n}
  (M : GeometricMarkingGroup P) (a b : Fin r → PSLAxis R.val)

private theorem fixes_conjugacy_of_signed_word {Δ : Type*} [Group Δ]
    (f : MulAut Δ) {u v : Δ} (h : ∃ d : Δ, v = d*u*d⁻¹ ∨ v = d*u⁻¹*d⁻¹)
    (hFix : ∃ d : Δ, f u = d*u*d⁻¹) : ∃ d : Δ, f v = d*v*d⁻¹ := by
  obtain ⟨d,h | h⟩ := h <;> obtain ⟨e,he⟩ := hFix <;> refine ⟨f d*e*d⁻¹,?_⟩
  · rw [h,map_mul,map_mul,map_inv,he]
    group
  · rw [h,map_mul,map_mul,map_inv,map_inv,he]
    group

/-- Signed choices of the same original ordered primitive words give the
same subgroup of the common ambient marking group. -/
theorem original_ordered_oriented_stabilizers_equiv_of_signed_words
    (hWords : ∀ i, pslConjugateOrInverse (a i).deck (b i).deck) :
    ∃ e : referenceOrderedOrientedStabilizer M a ≃* referenceOrderedOrientedStabilizer M b,
      ∀ k, (e k).val.val = k.val.val := by
  classical
  let G := MappingClass P M
  let A := referenceOrderedOrientedStabilizer M a
  let B := referenceOrderedOrientedStabilizer M b
  let unA := referenceOrderedTupleStabilizer M (fun i => (a i).deck)
  let unB := referenceOrderedTupleStabilizer M (fun i => (b i).deck)
  let p : A →* G := unA.subtype.comp A.subtype
  let q : B →* G := unB.subtype.comp B.subtype
  have hp : Injective p := Subtype.val_injective.comp Subtype.val_injective
  have hq : Injective q := Subtype.val_injective.comp Subtype.val_injective
  have hChar (c : Fin r → PSLAxis R.val) (k : G) :
      (∃ j : referenceOrderedOrientedStabilizer M c, j.val.val = k) ↔
        ∀ i, k • ConjClasses.mk (c i).deck = ConjClasses.mk (c i).deck := by
    constructor
    · rintro ⟨j,rfl⟩ i
      exact congrFun j.property i
    · intro hk
      let : M.inner.Normal := M.inner_normal
      obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k
      have hLift : mappingClassOf P M f = k := hf
      have hWord (i : Fin r) : ∃ d : Deck R.val, f.val (c i).deck = d*(c i).deck*d⁻¹ := by
        have h := hk i
        rw [←hLift,markingClassOf_conjClass] at h
        obtain ⟨d,hd⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
        exact ⟨d,hd.symm⟩
      let j : referenceOrderedTupleStabilizer M (fun i => (c i).deck) :=
        ⟨mappingClassOf P M f,(markingClassOf_mem_referenceOrderedTupleStabilizer M
          (fun i => (c i).deck) f).mpr (fun i => by
            obtain ⟨d,hd⟩ := hWord i
            exact ⟨d,Or.inl hd⟩)⟩
      have hj : j ∈ referenceOrderedOrientedStabilizer M c := by
        change (fun i => j.val • ConjClasses.mk (c i).deck) = fun i => ConjClasses.mk (c i).deck
        exact funext fun i => by change mappingClassOf P M f • _ = _; rw [hLift]; exact hk i
      exact ⟨⟨j,hj⟩,hLift⟩
  have hCharacter (k : G) : (∀ i, k • ConjClasses.mk (a i).deck = ConjClasses.mk (a i).deck) ↔
      ∀ i, k • ConjClasses.mk (b i).deck = ConjClasses.mk (b i).deck := by
    let : M.inner.Normal := M.inner_normal
    obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k
    have hLift : mappingClassOf P M f = k := hf
    have hConj (u : Deck R.val) : ConjClasses.mk (f.val u) = ConjClasses.mk u ↔
        ∃ d : Deck R.val, f.val u = d*u*d⁻¹ := by
      constructor
      · intro h
        obtain ⟨d,hd⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h.symm)
        exact ⟨d,hd.symm⟩
      · rintro ⟨d,hd⟩
        exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨d,hd.symm⟩)).symm
    have hRead (u : Deck R.val) : k • ConjClasses.mk u = ConjClasses.mk u ↔
        ∃ d : Deck R.val, f.val u = d*u*d⁻¹ := by
      rw [←hLift,markingClassOf_conjClass]
      exact hConj u
    constructor
    · intro h i
      exact (hRead _).mpr (fixes_conjugacy_of_signed_word f.val (hWords i) ((hRead _).mp (h i)))
    · intro h i
      exact (hRead _).mpr
        (fixes_conjugacy_of_signed_word f.val (pslConjugateOrInverse_equivalence.symm (hWords i)) ((hRead _).mp (h i)))
  have hRange : p.range = q.range := by
    ext k
    change (∃ j : A, j.val.val = k) ↔ ∃ j : B, j.val.val = k
    exact ((hChar a k).trans (hCharacter k)).trans (hChar b k).symm
  let eA : A ≃* p.range := MulEquiv.ofBijective p.rangeRestrict
    ⟨fun _ _ he => hp (congrArg (fun t : p.range => t.val) he),fun ⟨k,hk⟩ => by
      obtain ⟨j,hj⟩ := hk
      exact ⟨j,Subtype.ext hj⟩⟩
  let eB : B ≃* q.range := MulEquiv.ofBijective q.rangeRestrict
    ⟨fun _ _ he => hq (congrArg (fun t : q.range => t.val) he),fun ⟨k,hk⟩ => by
      obtain ⟨j,hj⟩ := hk
      exact ⟨j,Subtype.ext hj⟩⟩
  let e := eA.trans ((MulEquiv.subgroupCongr hRange).trans eB.symm)
  refine ⟨e,fun k => ?_⟩
  change (eB (e k)).val = (eA k).val
  change (eB (eB.symm ((MulEquiv.subgroupCongr hRange) (eA k)))).val = (eA k).val
  rw [eB.apply_symm_apply]
  rfl

variable (Γ : SurfaceGroup) {k : ℕ} (a₀ : Fin r → PSLAxis Γ) (b₀ : Fin k → PSLAxis Γ)

/-- Equal physical complements have the same actual lifted regions and
stabilizers even when the chosen ordered primitive axes differ. -/
theorem exists_original_equal_open_cut_chambers
    (hOpen : cutOpen Γ a₀ = cutOpen Γ b₀) :
    ∃ e : Vertex Γ a₀ ≃ Vertex Γ b₀, ∀ u : Vertex Γ a₀,
      CutTree.componentRegion Γ a₀ u = CutTree.componentRegion Γ b₀ (e u) ∧
      CutTree.componentStabilizer Γ a₀ u = CutTree.componentStabilizer Γ b₀ (e u) := by
  let F : CutPoint Γ a₀ ≃ₜ CutPoint Γ b₀ := Homeomorph.setCongr hOpen
  let e : Vertex Γ a₀ ≃ Vertex Γ b₀ :=
    { toFun := F.continuous.connectedComponentsMap
      invFun := F.symm.continuous.connectedComponentsMap
      left_inv := fun u => by
        obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe u
        rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,F.symm_apply_apply]
      right_inv := fun u => by
        obtain ⟨z,rfl⟩ := ConnectedComponents.surjective_coe u
        rw [Continuous.connectedComponentsMap_mk,Continuous.connectedComponentsMap_mk,F.apply_symm_apply] }
  have hRegion (u : Vertex Γ a₀) : CutTree.componentRegion Γ a₀ u = CutTree.componentRegion Γ b₀ (e u) := by
    ext z
    constructor
    · rintro ⟨hz,rfl⟩
      refine ⟨hOpen ▸ hz,?_⟩
      change ConnectedComponents.mk _ = F.continuous.connectedComponentsMap (ConnectedComponents.mk ⟨z,hz⟩)
      rw [Continuous.connectedComponentsMap_mk]
      rfl
    · rintro ⟨hz,hz'⟩
      refine ⟨hOpen.symm ▸ hz,e.injective ?_⟩
      change F.continuous.connectedComponentsMap (ConnectedComponents.mk _) = _
      rw [Continuous.connectedComponentsMap_mk]
      exact hz'
  refine ⟨e,fun u => ⟨hRegion u,?_⟩⟩
  ext d
  rw [mem_componentStabilizer_iff_region,mem_componentStabilizer_iff_region,hRegion]

/-- Chamberwise-inner action is intrinsic to the same original open
cut, independently of the chosen ordered primitive representatives. -/
theorem original_chamberwise_inner_iff_of_equal_open_cut (hOpen : cutOpen Γ a₀ = cutOpen Γ b₀)
    (f : MulAut (Deck Γ)) :
    (∀ u : Vertex Γ a₀, ∃ d : Deck Γ, ∀ b : Deck Γ, b • u = u → f b = d*b*d⁻¹) ↔
      (∀ v : Vertex Γ b₀, ∃ d : Deck Γ, ∀ b : Deck Γ, b • v = v → f b = d*b*d⁻¹) := by
  obtain ⟨e,he⟩ := exists_original_equal_open_cut_chambers Γ a₀ b₀ hOpen
  have hFix (u : Vertex Γ a₀) (b : Deck Γ) : b • u = u ↔ b • e u = e u := by
    change componentAction Γ a₀ b u = u ↔ componentAction Γ b₀ b (e u) = e u
    rw [←mem_componentStabilizer_iff Γ a₀ u b,←mem_componentStabilizer_iff Γ b₀ (e u) b,(he u).2]
  constructor
  · intro h v
    obtain ⟨u,rfl⟩ := e.surjective v
    obtain ⟨d,hd⟩ := h u
    exact ⟨d,fun b hb => hd b ((hFix u b).mpr hb)⟩
  · intro h u
    obtain ⟨d,hd⟩ := h (e u)
    exact ⟨d,fun b hb => hd b ((hFix u b).mp hb)⟩

end WP.V5.GenuineChildCut
