import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinNullFoldPlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamInterior
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinPlaneTransport

/-! The true folded cusp is the unique ideal zero of its projective roof
plane, so a matched cubic seam also transports its actual folded leaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet

namespace WP.V5.Brownian.BC
open Common WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation

private theorem physical_support_ideal_zero_iff (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (c : ℝ) (hc : 0 < c) : kleinPhysicalSupport p c q = 0 ↔ q = p := by
  have hNorm (z : ℂ) (hz : ‖z‖ = 1) : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := congrArg (fun a : ℝ => a ^ 2) hz
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  unfold kleinPhysicalSupport
  rw [mul_eq_zero]
  simp only [hc.ne',false_or,sub_eq_zero,Complex.star_def,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  constructor
  · intro h
    have hs : (q.re - p.re) ^ 2 + (q.im - p.im) ^ 2 = 0 := by
      nlinarith only [hNorm p hp,hNorm q hq,h]
    exact Complex.ext (by nlinarith only [hs,sq_nonneg (q.im - p.im)])
      (by nlinarith only [hs,sq_nonneg (q.re - p.re)])
  · intro he
    rw [he]
    nlinarith only [hNorm p hp]

private theorem actual_origin_fold_plane_ideal_zero_iff (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (A : Vertex (.inl t.val) × R.cusps.lift.group)
    (hA : vertexAngles (.inl t.val) A.1 = none) (q : ℂ) (hq : ‖q‖ = 1) :
    finiteOriginKleinAtlasPlane t R A q = 0 ↔ q = finiteOriginKleinTileCorner t R A 2 := by
  let i := R.leafLabels.symm ⟨A.1,hA⟩
  have hi : ((R.leafLabels i).val,A.2) = A := Prod.ext
    (congrArg Subtype.val (R.leafLabels.apply_symm_apply ⟨A.1,hA⟩)) rfl
  obtain ⟨c,hc,hC⟩ := actual_finite_folded_tile_plane_eq_ideal_support t R i A.2
  rw [hi] at hC
  rw [hC]
  exact physical_support_ideal_zero_iff _ q (finiteOriginKleinTileCorner_norm t R A 2) hq c hc

/-- Projectively agreeing on a true folded interior carries its unique
ideal cusp into the true folded cusp of the other original atlas tile. -/
theorem actual_origin_folded_cusp_transport_of_interior (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (g : GL (Fin 2) ℝ)
    (B : Vertex (.inl t.val) × R.cusps.lift.group)
    (C : Vertex (.inl s.val) × S.cusps.lift.group) (c : ℝ)
    (hRoof : ∀ p ∈ ball (0 : ℂ) 1,
      kleinActionDenom g p * finiteOriginKleinRoof s S (kleinAction g p) =
        c * finiteOriginKleinRoof t R p)
    (hB : vertexAngles (.inl t.val) B.1 = none)
    {q : ℂ} (hqB : q ∈ interior (finiteOriginKleinAtlasTile t R B))
    (hqC : kleinAction g q ∈ interior (finiteOriginKleinAtlasTile s S C)) :
    vertexAngles (.inl s.val) C.1 = none ∧
      kleinAction g (finiteOriginKleinTileCorner t R B 2) =
        finiteOriginKleinTileCorner s S C 2 := by
  let p := finiteOriginKleinTileCorner t R B 2
  let K := kleinAction g
  have hp := finiteOriginKleinTileCorner_norm t R B 2
  have hpD : p ∈ closedBall (0 : ℂ) 1 := mem_closedBall.mpr (by rw [dist_zero_right,hp])
  have hKp : ‖K p‖ = 1 := (kleinAction_norm_one_iff g hp.le).mpr hp
  have hP := (actual_origin_fold_plane_ideal_zero_iff t R B hB p hp).mpr rfl
  have hT := actual_origin_atlas_planes_transport_of_interior t s R S g B C c hRoof hqB hqC p hpD
  rw [hP,mul_zero] at hT
  have hQ := (mul_eq_zero.mp hT).resolve_left (kleinActionDenom_pos_closed g p hp.le).ne'
  cases hC : vertexAngles (.inl s.val) C.1 with
  | none =>
    exact ⟨rfl,(actual_origin_fold_plane_ideal_zero_iff s S C hC (K p) hKp).mp hQ⟩
  | some ab =>
    let J := finiteOriginKleinChart s S C.1
    obtain ⟨y,_,_,hPos,hPlane⟩ := actual_finite_cubic_tile_plane_eq_support s S C.1 ab hC
      J (finiteOriginKleinChart_mk s S C.1) C.2
    change finiteOriginKleinAtlasPlane s S C = _ at hPlane
    rw [hPlane] at hQ
    exact ((originKleinSupportPlane_pos _ hPos (K p) hKp.le).ne' hQ).elim

set_option maxHeartbeats 1700000 in
-- The actual target side partner is forced to be a folded leaf by its null pole.
/-- Across a transported original cubic side, the physical folded
neighbor has the same developed triangle and its actual ideal cusp. -/
theorem actual_origin_folded_ordinary_seam_transport (t s : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (S : FiniteRealization s.val) (A : SL(2, ℝ)) (c : ℝ)
    (v w : Vertex (.inl t.val)) (d : R.cusps.lift.group)
    (E : Vertex (.inl s.val) × S.cusps.lift.group) (j r : Fin 3)
    (hAdj : AdjacentSides (.inl t.val) v j w 0 ∨ AdjacentSides (.inl t.val) w 0 v j)
    (hLeaf : vertexAngles (.inl t.val) w = none)
    (hE : (vertexAngles (.inl s.val) E.1).isSome) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ A
    let K := kleinAction g
    let G := finiteOriginKleinTileCorner t R (v,d)
    let H := finiteOriginKleinTileCorner t R (w,d)
    let I := finiteOriginKleinTileCorner s S E
    (∀ p ∈ ball (0 : ℂ) 1,
      kleinActionDenom g p * finiteOriginKleinRoof s S (K p) = c * finiteOriginKleinRoof t R p) →
    range I = K '' range G → K (G j) = I r →
    ∃ C : Vertex (.inl s.val) × S.cusps.lift.group,
      let J := finiteOriginKleinTileCorner s S C
      vertexAngles (.inl s.val) C.1 = none ∧ C.2 = E.2 ∧
      (AdjacentSides (.inl s.val) E.1 r C.1 0 ∨ AdjacentSides (.inl s.val) C.1 0 E.1 r) ∧
      ∀ k : Fin 3, K (H k) = J k := by
  intro g K G H I hRoof hRange hStart
  have hSource : G j = H 1 ∧ G (j + 1) = H 0 := by
    let V := finiteOriginKleinChart t R v
    let W := finiteOriginKleinChart t R w
    rcases hAdj with h | h
    · have hSeam := actual_finite_klein_seam_corners R.geometry.atlas v w j 0 h V W
        (d : SL(2, ℝ)) (finiteOriginKleinChart_mk t R v) (finiteOriginKleinChart_mk t R w)
      exact ⟨hSeam.1,hSeam.2.1⟩
    · have hSeam := actual_finite_klein_seam_corners R.geometry.atlas w v 0 j h W V
        (d : SL(2, ℝ)) (finiteOriginKleinChart_mk t R w) (finiteOriginKleinChart_mk t R v)
      exact ⟨hSeam.2.1.symm,hSeam.1.symm⟩
  obtain ⟨C,l,hMatch₀,hMatch₁,_⟩ := actual_finiteAtlas_klein_side_partner_all s S E r
  obtain ⟨q,hqB,hqC⟩ := actual_origin_opposite_tile_interiors_overlap t s R S A (v,d) (w,d) E C
    j 0 r l hSource.1 hSource.2 hMatch₀ hMatch₁ hRange hStart
  obtain ⟨hC,hApex⟩ := actual_origin_folded_cusp_transport_of_interior t s R S g (w,d) C
    c hRoof hLeaf hqB hqC
  obtain ⟨hd,hSide⟩ :=
    actual_origin_cubic_seam_recovers_finite_incidence s S E C r l hE hMatch₀ hMatch₁
  have hl : l = 0 := by
    rcases hSide with h | h
    · exact h.1
    · exact actual_ordinary_parent_side_zero_of_leaf s C.1 E.1 l r h hC
  subst l
  let J := finiteOriginKleinTileCorner s S C
  have hEnd := (actual_origin_tile_corner_cyclic_transport t s R S A (v,d) E j r hRange hStart).1
  have h₀ : K (H 0) = J 0 := (congrArg K hSource.2.symm).trans (hEnd.trans hMatch₁)
  have h₁ : K (H 1) = J 1 := (congrArg K hSource.1.symm).trans (hStart.trans hMatch₀)
  refine ⟨C,hC,hd,hSide,fun k => ?_⟩
  fin_cases k
  · exact h₀
  · exact h₁
  · exact hApex

end WP.V5.Brownian.BC
