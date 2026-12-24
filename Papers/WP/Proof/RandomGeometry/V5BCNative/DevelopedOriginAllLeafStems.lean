import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCyclicFrontier

/-! Each original folded leaf has its physical terminal spine ray. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Brownian.BC.CyclicReroot

open Common WP.V5.Brownian.BC.Geometry OpeningHead VertexRoot
open WP.V5.Local WP.V5.Local.Representation

private theorem successor_leaf_rank (s : Shape) (i : LeafIndex s)
    (hi : 0 < (leafOrder s i).val) :
    (leafOrder (successorShape s) (successorLeafEquiv s i)).val = (leafOrder s i).val-1 := by
  have hNe : leafOrder s i ≠ 0 := Fin.val_ne_zero_iff.mp hi.ne'
  unfold successorLeafEquiv
  simp only [Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply,Fin.val_cast]
  exact coe_finRotate_symm_of_ne_zero hNe

/-- The literal spine condition on the normalized coordinate of this
folded leaf chart, using the original quotient and its red frontier. -/
def finiteLeafOnOriginFrontier (F : ClassicalFiniteGeometrySource) (t : StrictFiniteTree 0)
    (i : LeafIndex t.val.1) (z : ℍ) : Prop :=
  let R := F.realize t
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  let P := finiteOriginUnitFrame t R
  ∃ a : Deck Γ, P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart (actualLeafVertex t.val i) • z)) ∈
    frontier (originHeightCell R.cusps.lift.group P)

/-- The literal cyclic leaf successor carries the physical spine test
pointwise in the same folded chart coordinates. -/
theorem actual_successor_finiteLeafOnOriginFrontier_iff (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (i : LeafIndex t.val.1) (z : ℍ) :
    let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
      (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
    finiteLeafOnOriginFrontier F t i z ↔
      finiteLeafOnOriginFrontier F t' (successorLeafEquiv t.val.1 i) z := by
  intro t'
  let R := F.realize t
  let R' := F.realize t'
  let v := actualLeafVertex t.val i
  let v' := actualLeafVertex t'.val (successorLeafEquiv t.val.1 i)
  obtain ⟨C,hChart,hFront⟩ := actual_successor_origin_frontier_iff F t
  have hv : IsLeaf (.inl t.val) v := actual_vertexAngles_leaf t.val i
  have h := hFront (R.geometry.atlas.chart v • z)
  have hMap : C • (R.geometry.atlas.chart v • z) = R'.geometry.atlas.chart v' • z := by
    rw [←mul_smul]
    have he : C*R.geometry.atlas.chart v = R'.geometry.atlas.chart
        (successorGeometricVertexEquiv t.val v) := hChart v hv
    rw [he,show successorGeometricVertexEquiv t.val v = v' from successorGeometricVertex_leaf t.val i]
  rw [hMap] at h
  exact h

/-- Each original folded leaf's entire terminal ray lies in one single
actual deck copy of the physical red frontier. The witness is uniform
along the ray and is carried by the cyclic chart correspondence. -/
theorem actual_finiteLeaf_terminal_ray_fixed_origin_deck
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves) (i : LeafIndex t.val.1) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    ∃ (a : Deck (actualGroup R.geometry.atlas R.geometry.holonomy)) (y : ℝ),
      0 < y ∧ ∀ z : ℍ, z.re = 1/2 → y ≤ z.im →
        P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart (actualLeafVertex t.val i) • z)) ∈
          frontier (originHeightCell R.cusps.lift.group P) := by
  have hMain (k : ℕ) : ∀ (t : StrictFiniteTree 0), 2 ≤ t.val.1.numLeaves →
      ∀ (i : LeafIndex t.val.1), (leafOrder t.val.1 i).val = k →
        let R := F.realize t
        let P := finiteOriginUnitFrame t R
        ∃ (a : Deck (actualGroup R.geometry.atlas R.geometry.holonomy)) (y : ℝ),
          0 < y ∧ ∀ z : ℍ, z.re = 1/2 → y ≤ z.im →
            P⁻¹ • ((a:PSL2) • (R.geometry.atlas.chart (actualLeafVertex t.val i) • z)) ∈
              frontier (originHeightCell R.cusps.lift.group P) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t hN i hk R P
      by_cases hZero : k = 0
      · have hi : i = Sum.inl () := (leafOrder t.val.1).injective
          (Fin.ext (by rw [hk,hZero,leafOrder_incoming]))
        subst i
        obtain ⟨v,hv⟩ := hBC t R hN
        refine ⟨1,v.im,v.im_pos,fun z hz hY => ?_⟩
        have hRe := ((old_opening_actual_three_origin_ratios t R hN v).mp ⟨hv.1,hv.2.1⟩).1
        have hzStem : z ∈ oldOpeningRootVoronoiStem t R := by
          rw [old_opening_root_voronoi_stem_eq_ray t R hN hv]
          exact ⟨hz.trans hRe.symm,hY⟩
        have hq := mem_image_of_mem (fun u : ℍ => P⁻¹ • u) hzStem
        rw [finiteOrigin_old_root_stem_eq_actual_red_arc t R] at hq
        change P⁻¹ • ((1:PSL2) • (R.geometry.atlas.chart (rootVertex (.inl t.val)) • z)) ∈ _
        simpa only [R.geometry.atlas.root_chart,one_smul] using hq.1
      · let t' : StrictFiniteTree 0 := ⟨successorFiniteTree t.val,
          (successorCoordinates_free_iff t.val.1 t.val.2).mpr t.property⟩
        let i' : LeafIndex t'.val.1 := successorLeafEquiv t.val.1 i
        let v := actualLeafVertex t.val i
        let v' := actualLeafVertex t'.val i'
        let R' := F.realize t'
        have hN' : 2 ≤ t'.val.1.numLeaves := (successor_numLeaves t.val.1).symm ▸ hN
        have hRank : (leafOrder t'.val.1 i').val = k-1 := by
          rw [show (leafOrder t'.val.1 i').val = (leafOrder t.val.1 i).val-1 from
            successor_leaf_rank t.val.1 i (by omega),hk]
        obtain ⟨b,y,hy,h⟩ := ih (k-1) (by omega) t' hN' i' hRank
        obtain ⟨C,hChart,e,he⟩ := actual_successor_origin_frontier_correspondence F t
        let a := e.symm b
        refine ⟨a,y,hy,fun z hz hY => ?_⟩
        have hMap : C • (R.geometry.atlas.chart v • z) = R'.geometry.atlas.chart v' • z := by
          rw [←mul_smul]
          have hv : IsLeaf (.inl t.val) v := actual_vertexAngles_leaf t.val i
          have hW : C*R.geometry.atlas.chart v = R'.geometry.atlas.chart
              (successorGeometricVertexEquiv t.val v) := hChart v hv
          rw [hW,show successorGeometricVertexEquiv t.val v = v' from successorGeometricVertex_leaf t.val i]
        have hDeck : e a = b := e.apply_symm_apply b
        apply (he a (R.geometry.atlas.chart v • z)).mpr
        rw [hDeck,hMap]
        exact h z hz hY
  exact hMain _ t hN i rfl

/-- Every actual folded leaf has a terminal vertical ray on the original
nearest-origin spine. The leaf rank descends under the actual cyclic
recoding, so the registered ordinary root corner suffices for every
physical leaf without changing the underlying quotient. -/
theorem actual_finiteLeaf_terminal_ray_on_originFrontier
    (hBC : ClassicalBCOldRootDelaunay) (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (hN : 2 ≤ t.val.1.numLeaves)
    (i : LeafIndex t.val.1) :
    ∃ y : ℝ, 0 < y ∧ ∀ z : ℍ, z.re = 1/2 → y ≤ z.im →
      finiteLeafOnOriginFrontier F t i z := by
  obtain ⟨a,y,hy,h⟩ := actual_finiteLeaf_terminal_ray_fixed_origin_deck hBC F t hN i
  exact ⟨y,hy,fun z hz hY => ⟨a,h z hz hY⟩⟩

end WP.V5.Brownian.BC.CyclicReroot
