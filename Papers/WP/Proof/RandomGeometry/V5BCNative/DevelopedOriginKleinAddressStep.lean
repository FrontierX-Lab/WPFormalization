import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinRootAnchor

/-! The exact transported atlas preserves each literal left or right
descendant when the incoming original ordered chart is fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common OpeningHead WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- A valid original child address has a cubic parent at its literal prefix. -/
theorem actual_finite_address_parent_cubic_of_child (t : StrictFiniteTree 0)
    (v w : Vertex (.inl t.val)) (p : List Bool) (bit : Bool)
    (hv : v.val = some p) (hw : w.val = some (p ++ [bit])) :
    (vertexAngles (.inl t.val) v).isSome := by
  have h := w.property
  rw [hw] at h
  change (trace (.inl t.val) (p ++ [bit])).isSome = true at h
  rw [FirstCut.trace_append_one] at h
  cases he : trace (.inl t.val) p with
  | none => simp [he] at h
  | some state =>
    obtain ⟨q,l⟩ := state
    cases q with
    | spine n => simp [he,nextState] at h
    | finite a =>
      cases a with
      | nil => simp [he,nextState] at h
      | node x left right => simp [vertexAngles,hv,he,nodeAngles]

private theorem adjacent_side_child_address {c : Code} (V W : Vertex c) (p : List Bool)
    (b : Bool) (hV : V.val = some p)
    (h : AdjacentSides c V (if b then 2 else 1) W 0) : W.val = some (p ++ [b]) := by
  obtain ⟨_,q,hq,hRoot | ⟨r,a,hqa,hVr,hJ⟩⟩ := h
  · rw [hV] at hRoot
    simp at hRoot
  · have hp : r = p := Option.some.inj (hVr.symm.trans hV)
    have hb : a = b := by cases a <;> cases b <;> simp_all
    rw [hq,hqa,hp,hb]

private theorem ordered_corner_match_range {K : ℂ → ℂ} {G H : Fin 3 → ℂ}
    (h : ∀ k, K (G k) = H k) : range H = K '' range G := by
  ext q
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨G k,⟨k,rfl⟩,h k⟩
  · rintro ⟨_,⟨k,rfl⟩,rfl⟩
    exact ⟨k,(h k).symm⟩

set_option maxHeartbeats 2150000 in
-- Ordinary original incidence fixes the directed side and the common deck copy.
/-- At a pair of matched ordered parent charts in the original atlases,
an original left or right child is carried to the same literal address,
with the same cubic/leaf case and all its physical corner indices. -/
theorem actual_origin_marked_address_child_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val)
    (hN : 2 ≤ t.val.1.numLeaves) (hN' : 2 ≤ s.val.1.numLeaves)
    (A : SL(2, ℝ)) (e : R.cusps.lift.group ≃* S.cusps.lift.group)
    (he : ∀ (a : R.cusps.lift.group) (z : ℍ),
      (e a : SL(2, ℝ)) • (A • z) = A • ((a : SL(2, ℝ)) • z))
    (v w : Vertex (.inl t.val)) (V : Vertex (.inl s.val))
    (d : R.cusps.lift.group) (D : S.cusps.lift.group) (p : List Bool) (b : Bool)
    (hv : v.val = some p) (hw : w.val = some (p ++ [b])) (hV : V.val = some p)
    (hCubic : (vertexAngles (.inl s.val) V).isSome) :
    let i : Fin (t.val.1.numLeaves + 2) := ⟨t.val.1.numLeaves + 1, by omega⟩
    let j : Fin (s.val.1.numLeaves + 2) := ⟨s.val.1.numLeaves + 1, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels i)
    let Q := S.cusps.atlas.scaling (S.cusps.labels j)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
    K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ →
    (∀ k, K (finiteOriginKleinTileCorner t R (v, d) k) = finiteOriginKleinTileCorner s S (V, D) k) →
    ∃ W : Vertex (.inl s.val), W.val = some (p ++ [b]) ∧
      (vertexAngles (.inl t.val) w).isSome = (vertexAngles (.inl s.val) W).isSome ∧
      ∀ k, K (finiteOriginKleinTileCorner t R (w, d) k) =
        finiteOriginKleinTileCorner s S (W, D) k := by
  intro i j P Q K hPole hParent
  let B := (V, D)
  let G := finiteOriginKleinTileCorner t R (v, d)
  let H := finiteOriginKleinTileCorner t R (w, d)
  let I := finiteOriginKleinTileCorner s S B
  let x : Fin 3 := if b then 2 else 1
  have hX : x ≠ 0 := by cases b <;> decide
  have hRange : range I = K '' range G := ordered_corner_match_range hParent
  have hSide : AdjacentSides (.inl t.val) v x w 0 :=
    ⟨rfl,p ++ [b],hw,Or.inr ⟨p,b,rfl,hv,rfl⟩⟩
  cases hW : vertexAngles (.inl t.val) w with
  | none =>
    obtain ⟨α,_,_,hRoof⟩ :=
      actual_origin_boundary_weight_and_roof_transport t s R S A e he hPole
    obtain ⟨C,hLeaf,hDeck,hC,hCorners⟩ := actual_origin_folded_ordinary_seam_transport t s R S A
      (2 * α) v w d B x x (Or.inl hSide) hW hCubic hRoof hRange (hParent x)
    have hOrd := hC.resolve_right (fun h => hX h.1)
    have hCpair : C = (C.1, D) := Prod.ext rfl hDeck
    have hAddress := adjacent_side_child_address V C.1 p b hV hOrd
    refine ⟨C.1,hAddress,by simp only [hLeaf],fun k => ?_⟩
    rw [←hCpair]
    exact hCorners k
  | some ab =>
    have hSourceCubic : (vertexAngles (.inl t.val) w).isSome := by simp [hW]
    obtain ⟨C,hMatch,_⟩ :=
      actual_origin_cubic_atlas_match t s R S hN hN' A e he ⟨(w, d),hSourceCubic⟩ hPole
    let J := finiteOriginKleinTileCorner s S C.val
    obtain ⟨r,l,hr,hl,hDeck,hInc⟩ :=
      actual_origin_cubic_ordinary_incidence_transport t s R S A v w d B C.val x 0
        (Or.inl hSide) hCubic hRange hMatch
    have hr' : r = x := finiteOriginKleinTileCorner_injective s S B (hr.symm.trans (hParent x))
    subst r
    have hOrd := hInc.resolve_right (fun h => hX h.1)
    have hl' : l = 0 := hOrd.1
    subst l
    have hAddress := adjacent_side_child_address V C.val.1 p b hV hOrd
    have hCpair : C.val = (C.val.1, D) := Prod.ext rfl hDeck
    obtain ⟨h₁,h₂⟩ :=
      actual_origin_tile_corner_cyclic_transport t s R S A (w, d) C.val 0 0 hMatch hl
    change K (H (0 + 1)) = J (0 + 1) at h₁
    change K (H (0 + 2)) = J (0 + 2) at h₂
    simp only [zero_add] at h₁ h₂
    refine ⟨C.val.1,hAddress,C.property.symm,fun k => ?_⟩
    rw [←hCpair]
    fin_cases k
    · exact hl
    · exact h₁
    · exact h₂

end WP.V5.Brownian.BC
