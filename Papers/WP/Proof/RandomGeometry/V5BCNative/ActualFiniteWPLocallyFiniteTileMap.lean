import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph.Lemmas

/-! Glue mutually compatible local homeomorphisms on closed, locally finite tile covers. -/

noncomputable section

open Set Function

namespace WP.V5.Brownian.BC.Geometry.ActualFiniteWPLocallyFiniteTileMap

variable {I X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private def gluedMap (S : I → Set X) (T : I → Set Y)
    (hCover : ∀ x : X, ∃ i, x ∈ S i) (f : ∀ i, S i → T i) (x : X) : Y :=
  f (Classical.choose (hCover x)) ⟨x,Classical.choose_spec (hCover x)⟩

omit [TopologicalSpace X] [TopologicalSpace Y] in
private theorem gluedMap_apply (S : I → Set X) (T : I → Set Y)
    (hCover : ∀ x : X, ∃ i, x ∈ S i) (f : ∀ i, S i → T i)
    (hAgree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      (f i ⟨x,hi⟩).val = (f j ⟨x,hj⟩).val) (i : I) (x : S i) :
    gluedMap S T hCover f x.val = (f i x).val :=
  hAgree _ _ x.val (Classical.choose_spec (hCover x.val)) x.property

private theorem continuous_gluedMap (S : I → Set X) (T : I → Set Y)
    (hCover : ∀ x : X, ∃ i, x ∈ S i) (f : ∀ i, S i → T i)
    (hAgree : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      (f i ⟨x,hi⟩).val = (f j ⟨x,hj⟩).val)
    (hLocal : LocallyFinite S) (hClosed : ∀ i, IsClosed (S i)) (hCont : ∀ i, Continuous (f i)) :
    Continuous (gluedMap S T hCover f) := by
  have hTotal : (⋃ i, S i) = univ :=
    eq_univ_iff_forall.mpr fun x => mem_iUnion.mpr (hCover x)
  apply hLocal.continuous hTotal hClosed
  intro i
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact (continuous_subtype_val.comp (hCont i)).congr
    (fun x => (gluedMap_apply S T hCover f hAgree i x).symm)

/-- The actual local identifications, together with their compatible inverses, yield one
ambient homeomorphism with the exact original tilewise values. -/
theorem exists_homeomorph_of_locally_finite_tile_maps (S : I → Set X) (T : I → Set Y)
    (hCoverS : ∀ x : X, ∃ i, x ∈ S i) (hCoverT : ∀ y : Y, ∃ i, y ∈ T i)
    (hLocalS : LocallyFinite S) (hLocalT : LocallyFinite T)
    (hClosedS : ∀ i, IsClosed (S i)) (hClosedT : ∀ i, IsClosed (T i))
    (F : ∀ i, S i ≃ₜ T i)
    (hF : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      (F i ⟨x,hi⟩).val = (F j ⟨x,hj⟩).val)
    (hG : ∀ i j (y : Y) (hi : y ∈ T i) (hj : y ∈ T j),
      ((F i).symm ⟨y,hi⟩).val = ((F j).symm ⟨y,hj⟩).val) :
    ∃ f : X ≃ₜ Y, ∀ i (x : S i), f x.val = (F i x).val := by
  let f := gluedMap S T hCoverS fun i => F i
  let g := gluedMap T S hCoverT fun i => (F i).symm
  have hf (i : I) (x : S i) : f x.val = (F i x).val := gluedMap_apply S T hCoverS _ hF i x
  have hg (i : I) (y : T i) : g y.val = ((F i).symm y).val := gluedMap_apply T S hCoverT _ hG i y
  let H : X ≃ₜ Y := {
    toFun := f
    invFun := g
    left_inv := by
      intro x
      obtain ⟨i,hI⟩ := hCoverS x
      let q : S i := ⟨x,hI⟩
      change g (f q.val) = q.val
      rw [hf i q,hg i (F i q),(F i).symm_apply_apply]
    right_inv := by
      intro y
      obtain ⟨i,hI⟩ := hCoverT y
      let q : T i := ⟨y,hI⟩
      change f (g q.val) = q.val
      rw [hg i q,hf i ((F i).symm q),(F i).apply_symm_apply]
    continuous_toFun := continuous_gluedMap S T hCoverS _ hF hLocalS hClosedS (fun i =>
      (F i).continuous)
    continuous_invFun := continuous_gluedMap T S hCoverT _ hG hLocalT hClosedT (fun i =>
      (F i).symm.continuous)
  }
  exact ⟨H,hf⟩

/-- A local union of closed tiles with disjoint interiors accounts for every tile
containing the central point of that open neighborhood. -/
theorem tile_mem_local_cover (S : I → Set X)
    (hDense : ∀ i, S i ⊆ closure (interior (S i)))
    (hDisjoint : Pairwise fun i j => Disjoint (interior (S i)) (interior (S j)))
    {x : X} {j : I} (hx : x ∈ S j) {U : Set X} (hU : IsOpen U) (hxU : x ∈ U)
    (L : Set I) (hCover : U ⊆ ⋃ i ∈ L, S i) : j ∈ L := by
  obtain ⟨z,hzU,hzJ⟩ := mem_closure_iff.mp (hDense j hx) U hU hxU
  obtain ⟨i,hi,hzI⟩ := mem_iUnion₂.mp (hCover hzU)
  obtain ⟨w,hwJ,hwI⟩ := mem_closure_iff.mp (hDense i hzI) (interior (S j)) isOpen_interior hzJ
  by_contra! hNot
  exact Set.disjoint_left.mp (hDisjoint (show i ≠ j from fun h => hNot (h ▸ hi))) hwI hwJ

end WP.V5.Brownian.BC.Geometry.ActualFiniteWPLocallyFiniteTileMap
