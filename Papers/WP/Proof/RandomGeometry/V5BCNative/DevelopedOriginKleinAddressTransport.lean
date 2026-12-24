import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAddressStep

/-! Rooted transport propagates through every original address in one
fixed deck copy of the target finite tree. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common OpeningHead WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- The separately marked old-root and origin cusps anchor the entire
actual oriented atlas. Every original valid address is preserved with
its original corner order and cubic/leaf case. -/
theorem actual_origin_marked_address_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z)) :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels i)
    let Q := S.cusps.atlas.scaling (S.cusps.labels j)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    let a := rootVertex (.inl t.val)
    let b := rootVertex (.inl s.val)
    K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ →
    (∃ d : S.cusps.lift.group, K (finiteOriginKleinTileCorner t R (a, 1) 2) =
      finiteOriginKleinTileCorner s S (b, d) 2) →
    ∃ d : S.cusps.lift.group, ∀ (p : List Bool) (hp : ValidAddress (.inl t.val) p),
      ∃ w : Vertex (.inl s.val), w.val = some p ∧
        let v := addressVertex (.inl t.val) p hp
        (vertexAngles (.inl t.val) v).isSome = (vertexAngles (.inl s.val) w).isSome ∧
        ∀ k, K (finiteOriginKleinTileCorner t R (v, 1) k) =
          finiteOriginKleinTileCorner s S (w, d) k := by
  intro i j P Q K a b hPole hRoot
  obtain ⟨D,hD⟩ := actual_origin_marked_root_tiles_transport t s R S hN hN' A e he hPole hRoot
  refine ⟨D,?_⟩
  intro p
  induction p using List.reverseRecOn with
  | nil =>
    intro hp
    let w := oldOpeningAdjacentVertex s.val
    have hv : addressVertex (.inl t.val) [] hp = oldOpeningAdjacentVertex t.val := Subtype.ext rfl
    refine ⟨w,rfl,?_⟩
    dsimp only
    rw [hv]
    refine ⟨?_,fun k => (hD k).2⟩
    rw [old_opening_adjacent_vertex_angles t.val hN,old_opening_adjacent_vertex_angles s.val hN']
    rfl
  | append_singleton p bit ih =>
    intro hp
    have hPrev : ValidAddress (.inl t.val) p := by
      change (trace (.inl t.val) (p ++ [bit])).isSome = true at hp
      rw [FirstCut.trace_append_one] at hp
      cases ht : trace (.inl t.val) p with
      | none => simp [ht] at hp
      | some r => simp [ValidAddress,ht]
    obtain ⟨V,hV,hStatus,hParent⟩ := ih hPrev
    let x := addressVertex (.inl t.val) p hPrev
    let y := addressVertex (.inl t.val) (p ++ [bit]) hp
    have hCubic := actual_finite_address_parent_cubic_of_child t x y p bit rfl rfl
    have hTarget : (vertexAngles (.inl s.val) V).isSome := hStatus ▸ hCubic
    exact actual_origin_marked_address_child_transport t s R S hN hN' A e he x y V 1 D p bit
      rfl rfl hV hTarget hPole hParent

end WP.V5.Brownian.BC
