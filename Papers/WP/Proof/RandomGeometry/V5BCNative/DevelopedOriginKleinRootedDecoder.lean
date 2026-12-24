import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinAddressTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinOrderedAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack

/-! The actual two-cusp marked isometry determines the literal complete
finite angle tree, including both child orders and every stored angle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common OpeningHead CyclicReroot ComponentPruning
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- Exact original root angle observations at all valid source addresses
determine the entire complete finite angle tree. -/
theorem angle_tree_eq_of_original_address_root_angles (u v : AngleTree)
    (h : ∀ p, (treeAfter u p).isSome →
      (treeAfter u p).bind treeRootAngles = (treeAfter v p).bind treeRootAngles) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | node ab l r =>
      have h₀ := h [] (by rfl)
      change (none : Option (ℝ × ℝ)) = some ab at h₀
      cases h₀
  | node ab l r ihL ihR =>
    cases v with
    | nil =>
      have h₀ := h [] (by rfl)
      change some ab = none at h₀
      cases h₀
    | node ab' L R =>
      have h₀ := h [] (by rfl)
      change some ab = some ab' at h₀
      have hp : ab = ab' := Option.some.inj h₀
      have hl : l = L := ihL L (by
        intro p hp
        have hs := h (false :: p) (by simpa only [treeAfter, List.foldl_cons, Option.bind_some,
          treeChild, Bool.false_eq_true, ite_false] using hp)
        exact hs)
      have hr : r = R := ihR R (by
        intro p hp
        have hs := h (true :: p) (by simpa only [treeAfter, List.foldl_cons, Option.bind_some,
          treeChild, ite_true] using hp)
        exact hs)
      rw [hp,hl,hr]

private theorem vertex_angles_eq_of_tree_after (t : FiniteTree)
    (v : Vertex (.inl t)) (p : List Bool) (hv : v.val = some p) :
    vertexAngles (.inl t) v =
      (treeAfter (decode t.1 t.2) p).bind treeRootAngles := by
  rw [←projectTraceTree_trace,←nodeAngles_projectTraceTree t (trace (.inl t) p)]
  simp only [vertexAngles,hv,Option.bind_some]

set_option maxHeartbeats 2100000 in
-- Recover the original angle at each address and then apply the literal packing inverse.
/-- The original finite Brownian realization is injective under actual
equivariant isometries preserving the origin and separately marked
old-root cusp orbit. This recovers the original strict tree itself. -/
theorem actual_origin_marked_finite_tree_injective (t s : StrictFiniteTree 0)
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
    t = s := by
  intro i j P Q K a b hPole hRoot
  obtain ⟨D,hD⟩ := actual_origin_marked_address_transport t s R S hN hN' A e he hPole hRoot
  let T := decode t.val.1 t.val.2
  let U := decode s.val.1 s.val.2
  have hTree : T = U := by
    apply angle_tree_eq_of_original_address_root_angles
    intro p hp
    have hP : ValidAddress (.inl t.val) p := by
      change (treeAfter (decode t.val.1 t.val.2) p).isSome = true at hp
      rw [←projectTraceTree_trace] at hp
      cases hTrace : trace (.inl t.val) p with
      | none => simp [hTrace,projectTraceTree] at hp
      | some state => simp [ValidAddress,hTrace]
    obtain ⟨W,hW,hSame,hCorners⟩ := hD p hP
    let V := addressVertex (.inl t.val) p hP
    rw [←vertex_angles_eq_of_tree_after t.val V p rfl,
      ←vertex_angles_eq_of_tree_after s.val W p hW]
    cases hVangle : vertexAngles (.inl t.val) V with
    | none =>
      change (vertexAngles (.inl t.val) V).isSome = _ at hSame
      rw [hVangle] at hSame
      cases hWangle : vertexAngles (.inl s.val) W with
      | none => rfl
      | some ac => simp [hWangle] at hSame
    | some ab =>
      change (vertexAngles (.inl t.val) V).isSome = _ at hSame
      rw [hVangle] at hSame
      obtain ⟨ab',hWangle⟩ := Option.isSome_iff_exists.mp hSame.symm
      have hAB := actual_origin_cubic_angles_eq_of_ordered_transport t s R S hN hN' A e he
        (V, 1) (W, D) ab ab' hVangle hWangle hPole hCorners
      exact (congrArg some hAB).trans hWangle.symm
  apply Subtype.ext
  exact (pack_decode t.val.1 t.val.2).symm.trans
    ((congrArg packAngleTree hTree).trans (pack_decode s.val.1 s.val.2))

end WP.V5.Brownian.BC
