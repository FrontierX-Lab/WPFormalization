import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinFoldedTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinCubicCorrespondence

/-! The separately marked old-root cusp anchors the transported actual
oriented atlas at the literal incoming vertex and its first cubic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common OpeningHead WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

/-- The original translated folded apex is the actual physical pole of
the corresponding labelled cusp frame. -/
theorem finite_origin_folded_apex_eq_labelled_cusp_pole (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (i : Fin (t.val.1.numLeaves + 1)) (d : R.cusps.lift.group) :
    let j : Fin (t.val.1.numLeaves + 2) := ⟨i.val, by omega⟩
    let P := R.cusps.atlas.scaling (R.cusps.labels j)
    finiteOriginKleinTileCorner t R ((R.leafLabels i).val, d) 2 =
      originKleinPole (P⁻¹ * ((d⁻¹ : R.cusps.lift.group) : SL(2, ℝ))) := by
  intro j P
  let S := finiteOriginKleinChart t R (R.leafLabels i).val
  have hS := finiteOriginKleinChart_mk t R (R.leafLabels i).val
  have hHeight (z : ℍ) : 1 / (S⁻¹ • z).im = 1 / (P⁻¹ • z).im := by
    have h := actual_finite_leaf_cusp_frame_height_eq t R i z
    change (P⁻¹ • z).im = ((R.geometry.atlas.chart (R.leafLabels i).val)⁻¹ • z).im at h
    rw [←hS,←QuotientGroup.mk_inv,mk_smul] at h
    rw [h]
  have hPole := (originKleinPole_eq_of_scaled_height S⁻¹ P⁻¹ one_pos (fun z => (hHeight z).symm)).1
  rw [Subgroup.coe_inv,originKleinPole_precompose,←hPole,
    originKleinPole_eq_actual_ideal_point S⁻¹,inv_inv]
  have hI : Complex.I ∈ closedBall (0 : ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d : SL(2, ℝ)) * S)) Complex.I = _
  exact slKleinAction_mul_closed (d : SL(2, ℝ)) S hI

/-- A matching physical ideal orbit determines the literal folded
vertex of the separately labelled retained cusp. -/
theorem actual_origin_folded_vertex_eq_of_labelled_pole (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (D : Vertex (.inl t.val) × R.cusps.lift.group)
    (hD : vertexAngles (.inl t.val) D.1 = none) (i : Fin (t.val.1.numLeaves + 1))
    (d : R.cusps.lift.group)
    (h : finiteOriginKleinTileCorner t R D 2 =
      finiteOriginKleinTileCorner t R ((R.leafLabels i).val, d) 2) :
    D.1 = (R.leafLabels i).val := by
  let k := R.leafLabels.symm ⟨D.1,hD⟩
  have hk : (R.leafLabels k).val = D.1 :=
    congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨D.1,hD⟩)
  have hPair : ((R.leafLabels k).val,D.2) = D := Prod.ext hk rfl
  have he := finite_origin_folded_apex_eq_labelled_cusp_pole t R k D.2
  have he' := finite_origin_folded_apex_eq_labelled_cusp_pole t R i d
  rw [hPair] at he
  have hEq := he.symm.trans (h.trans he')
  have hki : k = i := by
    by_contra hNe
    let m : Fin (t.val.1.numLeaves + 2) := ⟨k.val, by omega⟩
    let n : Fin (t.val.1.numLeaves + 2) := ⟨i.val, by omega⟩
    have hm : m ≠ n := fun he =>
      hNe (Fin.ext (congrArg (fun a : Fin (t.val.1.numLeaves + 2) => a.val) he))
    exact actual_labelled_cusp_klein_poles_ne R.cusps m n hm D.2 d hEq
  exact hk.symm.trans (congrArg (fun a => (R.leafLabels a).val) hki)

set_option maxHeartbeats 1800000 in
-- The folded cusp label and the directed root edge determine the exact incoming chart.
/-- Once the origin isometry sends the separately marked old-root cusp
into its original labelled orbit, it transports both original root
tiles, preserving their actual corner indices in one target deck copy. -/
theorem actual_origin_marked_root_tiles_transport (t s : StrictFiniteTree 0)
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
    let v := oldOpeningAdjacentVertex t.val
    let w := oldOpeningAdjacentVertex s.val
    let a := rootVertex (.inl t.val)
    let b := rootVertex (.inl s.val)
    K (originKleinPole P⁻¹) = originKleinPole Q⁻¹ →
    (∃ d : S.cusps.lift.group, K (finiteOriginKleinTileCorner t R (a, 1) 2) =
      finiteOriginKleinTileCorner s S (b, d) 2) →
    ∃ d : S.cusps.lift.group, ∀ k : Fin 3,
      K (finiteOriginKleinTileCorner t R (a, 1) k) = finiteOriginKleinTileCorner s S (b, d) k ∧
      K (finiteOriginKleinTileCorner t R (v, 1) k) = finiteOriginKleinTileCorner s S (w, d) k := by
  intro i j P Q K v w a b hPole hRoot
  have hSome : (vertexAngles (.inl t.val) v).isSome := by
    rw [old_opening_adjacent_vertex_angles t.val hN]
    rfl
  have hLeaf : vertexAngles (.inl t.val) a = none := rfl
  obtain ⟨E,hE,_⟩ := actual_origin_cubic_atlas_match t s R S hN hN' A e he ⟨(v, 1),hSome⟩ hPole
  obtain ⟨α,_,_,hRoof⟩ := actual_origin_boundary_weight_and_roof_transport t s R S A e he hPole
  let G := finiteOriginKleinTileCorner t R (v, 1)
  let I := finiteOriginKleinTileCorner s S E.val
  have hStart : K (G 0) ∈ range I := by
    rw [hE]
    exact ⟨G 0,⟨0,rfl⟩,rfl⟩
  obtain ⟨r,hr⟩ := hStart
  have hOrigSide : AdjacentSides (.inl t.val) a 0 v 0 :=
    ⟨rfl,[],rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
  obtain ⟨D,hD,hDeck,hSide,hFold⟩ := actual_origin_folded_ordinary_seam_transport t s R S A
    (2 * α) v a 1 E.val 0 r (Or.inr hOrigSide) hLeaf E.property hRoof hE hr.symm
  obtain ⟨δ,hδ⟩ := hRoot
  have hEq : finiteOriginKleinTileCorner s S D 2 =
      finiteOriginKleinTileCorner s S ((S.leafLabels 0).val, δ) 2 := by
    rw [S.rootLabel,←hδ,←hFold]
  have hB : D.1 = b :=
    (actual_origin_folded_vertex_eq_of_labelled_pole s S D hD 0 δ hEq).trans S.rootLabel
  have hBval : D.1.val = none := by rw [hB]; rfl
  have hOrder : E.val.1 = w ∧ r = 0 := by
    rcases hSide with hSide | hSide
    · obtain ⟨_,p,hp,_⟩ := hSide
      rw [hBval] at hp
      cases hp
    · obtain ⟨hR,p,hp,hCase⟩ := hSide
      rcases hCase with ⟨hP,_,_⟩ | ⟨q,bit,_,hQ,_⟩
      · exact ⟨Subtype.ext (hp.trans (congrArg some hP)),hR⟩
      · rw [hBval] at hQ
        cases hQ
  have hEpair : E.val = (w,E.val.2) := Prod.ext hOrder.1 rfl
  have hDpair : D = (b,E.val.2) := Prod.ext hB hDeck
  obtain ⟨h₁,h₂⟩ := actual_origin_tile_corner_cyclic_transport t s R S A (v, 1) E.val 0 r hE hr.symm
  have h₀ : K (G 0) = I 0 := hr.symm.trans (congrArg I hOrder.2)
  change K (G (0 + 1)) = I (r + 1) at h₁
  change K (G (0 + 2)) = I (r + 2) at h₂
  simp only [hOrder.2,zero_add] at h₁ h₂
  have hCubic (k : Fin 3) : K (G k) = I k := by
    fin_cases k
    · exact h₀
    · exact h₁
    · exact h₂
  refine ⟨E.val.2,fun k => ⟨?_,?_⟩⟩
  · rw [←hDpair]
    exact hFold k
  · rw [←hEpair]
    exact hCubic k

end WP.V5.Brownian.BC
