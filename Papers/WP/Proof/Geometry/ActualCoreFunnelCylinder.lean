import Papers.WP.Proof.Geometry.ActualCoreFunnelQuotient
import Papers.WP.Proof.Geometry.HyperbolicCyclicQuotient

/-! Each full original exterior funnel is the genuine open half-cylinder
of its original primitive matrix deck element. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.Geometry.HyperbolicModel.ConvexDomain

open Axial Classification CyclicCoordinates PrimitiveAxisBridge FiniteCut
open WP.External.HyperbolicPacking WP.Geometry.HyperbolicGaussBonnet
open WP.V5.Stage1.MarkedQuotientTransport

private theorem frame_side_preconnected (P : SL(2, ℝ)) :
    IsPreconnected {x : ℍ | (P⁻¹ • x).re < 0} ∧
    IsPreconnected {x : ℍ | 0 < (P⁻¹ • x).re} := by
  constructor
  · convert affine_open_side_preconnected (boundaryAxisAffine P) using 1
    ext x
    exact (boundaryAffine_neg_iff P x).symm
  · convert affine_open_side_preconnected (-boundaryAxisAffine P) using 1
    ext x
    change 0 < (P⁻¹ • x).re ↔ -(boundaryAxisAffine P (klein x)) < 0
    rw [neg_lt_zero]
    exact (boundaryAffine_pos_iff P x).symm

private theorem negative_frame_side_eq_neg_or_pos (P Q : SL(2, ℝ))
    (hAxis : range (conjugateAxis P) = range (conjugateAxis Q)) :
    {x : ℍ | (P⁻¹ • x).re < 0} = {x : ℍ | (Q⁻¹ • x).re < 0} ∨
      {x : ℍ | (P⁻¹ • x).re < 0} = {x : ℍ | 0 < (Q⁻¹ • x).re} := by
  let f (x : ℍ) := (P⁻¹ • x).re
  let g (x : ℍ) := (Q⁻¹ • x).re
  let U := {x | f x < 0}
  let V := {x | g x < 0}
  let W := {x | 0 < g x}
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hZero (x : ℍ) : f x = 0 ↔ g x = 0 := by
    rw [← frame_axis_iff P,← frame_axis_iff Q,hAxis]
  have hpU : IsPreconnected U := (frame_side_preconnected P).1
  have hOnU : ∀ x ∈ U, g x ≠ 0 := fun x hx hz => (ne_of_lt hx) ((hZero x).mpr hz)
  let z : ℍ := ⟨⟨-1,1⟩,by norm_num⟩
  let x := P • z
  have hx : x ∈ U := by
    change (P⁻¹ • (P • z)).re < 0
    rw [inv_smul_smul]
    norm_num [z,UpperHalfPlane.re]
  have hxP : f x < 0 := hx
  rcases lt_or_gt_of_ne (hOnU x hx) with hxV | hxW
  · left
    refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    · rcases same_strict_sign hpU g hg.continuousOn hOnU x y hx hy with h | h
      · exact False.elim (hxV.not_gt h.1)
      · exact h.2
    · have hOnV : ∀ t ∈ V, f t ≠ 0 := fun t ht hz => (ne_of_lt ht) ((hZero t).mp hz)
      rcases same_strict_sign (frame_side_preconnected Q).1 f hf.continuousOn
          hOnV x y hxV hy with h | h
      · exact False.elim (hxP.not_gt h.1)
      · exact h.2
  · right
    refine Subset.antisymm (fun y hy => ?_) (fun y hy => ?_)
    · rcases same_strict_sign hpU g hg.continuousOn hOnU x y hx hy with h | h
      · exact h.2
      · exact False.elim (hxW.not_gt h.1)
    · have hOnW : ∀ t ∈ W, f t ≠ 0 := fun t ht hz => (ne_of_gt ht) ((hZero t).mp hz)
      rcases same_strict_sign (frame_side_preconnected Q).2 f hf.continuousOn
          hOnW x y hxW hy with h | h
      · exact False.elim (hxP.not_gt h.1)
      · exact h.2

/-- Signed coordinates of the genuine primitive axis choose the exact
outside halfplane of this fixed physical wall. -/
theorem wallOutside_coordinateSign (C : Set ℍ) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (d : SL(2, ℝ)) (hd : 2 < |Matrix.trace d.val|)
    (hQ : range (conjugateAxis (conjugator d hd)) = i.val) :
    ∃ s : ℝ, s ≠ 0 ∧ ∀ x : ℍ,
      x ∈ wallOutside C o ho i ↔ 0 < s * (coordinates d hd x).1 := by
  let Q := conjugator d hd
  let P := wallFrame C o ho i
  have hQ' : range (conjugateAxis Q) = i.val := hQ
  have hP : range (conjugateAxis P) = i.val := (wallFrame_spec C o ho i).1
  have hSide := negative_frame_side_eq_neg_or_pos P Q (hP.trans hQ'.symm)
  rcases hSide with h | h
  · refine ⟨-1,by norm_num,fun x => ?_⟩
    change x ∈ {z : ℍ | (P⁻¹ • z).re < 0} ↔ 0 < -1 * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)
    rw [h]
    change (Q⁻¹ • x).re < 0 ↔ 0 < -1 * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)
    rw [neg_one_mul,neg_pos,div_neg_iff]
    simp [(Q⁻¹ • x).im_pos,not_lt_of_ge (Q⁻¹ • x).im_pos.le]
  · refine ⟨1,by norm_num,fun x => ?_⟩
    change x ∈ {z : ℍ | (P⁻¹ • z).re < 0} ↔ 0 < 1 * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)
    rw [h]
    change 0 < (Q⁻¹ • x).re ↔ 0 < 1 * ((Q⁻¹ • x).re / (Q⁻¹ • x).im)
    rw [one_mul,div_pos_iff_of_pos_right (Q⁻¹ • x).im_pos]

/-- Restrict the same genuine cyclic coordinate map to a prescribed
radial range, retaining both literal cylindrical coordinates. -/
theorem cyclicRadialCylinderHomeomorph
    (d : SL(2, ℝ)) (hd : 2 < |Matrix.trace d.val|) (s : ℝ) (hs : s ≠ 0)
    (T : Set ℝ) (U : Set ℍ)
    (hU : ∀ x : ℍ, x ∈ U ↔ s * (coordinates d hd x).1 ∈ T) :
    let K := Subgroup.zpowers d
    ∃ E : (OrbitSurface.projection K '' U) ≃ₜ (T × AddCircle (translationLength d)),
      ∀ x : U, ((E (imageProjection (OrbitSurface.projection K) U x)).1.val =
        s * (coordinates d hd x.val).1) ∧
      ((E (imageProjection (OrbitSurface.projection K) U x)).2 =
        (((coordinates d hd x.val).2 : ℝ) : AddCircle (translationLength d))) := by
  let K := Subgroup.zpowers d
  let N := (quotientHomeomorph d hd).trans
    ((Homeomorph.mulLeft₀ s hs).prodCongr (Homeomorph.refl (AddCircle (translationLength d))))
  have hN (x : ℍ) : N (OrbitSurface.projection K x) =
      (s * (coordinates d hd x).1,((coordinates d hd x).2 : AddCircle (translationLength d))) := rfl
  have hIm (w : OrbitSurface K) :
      w ∈ OrbitSurface.projection K '' U ↔ (N w).1 ∈ T := by
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [hN]
      exact (hU z).mp hz
    · intro hw
      obtain ⟨z,rfl⟩ := OrbitSurface.projection_surjective K w
      rw [hN] at hw
      exact ⟨z,(hU z).mpr hw,rfl⟩
  let M : (OrbitSurface.projection K '' U) ≃ₜ
      {w : ℝ × AddCircle (translationLength d) // w.1 ∈ T} := N.subtype hIm
  let J : {w : ℝ × AddCircle (translationLength d) // w.1 ∈ T} ≃ₜ
      T × AddCircle (translationLength d) := {
    toFun w := (⟨w.val.1,w.property⟩,w.val.2)
    invFun w := ⟨(w.1.val,w.2),w.1.property⟩
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  exact ⟨M.trans J,fun x => ⟨congrArg Prod.fst (hN x.val),congrArg Prod.snd (hN x.val)⟩⟩

/-- The complete literal open funnel has the original period circle and
the full outward radial ray, with its original angular coordinate. -/
theorem actual_wallOutside_open_cylinder
    (G : Subgroup SL(2, ℝ)) [DiscreteTopology G] [IsCancelSMul G ℍ]
    (C : Set ℍ) (hInv : Invariant G C) (hc : IsClosed C) (hconv : GeodesicallyConvex C)
    (hgeo : LocallyGeodesicBoundary C) (o : ℍ) (ho : o ∈ interior C)
    (i : BoundaryWall C) (u : PrimitiveAxis (DeckGroup G) univ) (hu : range u.axis = i.val) :
    let d := (((deckEquiv G).symm u.deck : G) : SL(2, ℝ))
    let U := wallOutside C o ho i
    ∃ (hd : 2 < |Matrix.trace d.val|)
      (E : (OrbitSurface.projection G '' U) ≃ₜ (Ioi (0 : ℝ) × AddCircle (translationLength d))),
      ∀ x : U, (E (imageProjection (OrbitSurface.projection G) U x)).2 =
        (((coordinates d hd x.val).2 : ℝ) : AddCircle (translationLength d)) := by
  let g : G := (deckEquiv G).symm u.deck
  let d : SL(2, ℝ) := g
  let K := Subgroup.zpowers d
  let U := wallOutside C o ho i
  have hDeck : u.deck = deckEquiv G g := ((deckEquiv G).apply_symm_apply u.deck).symm
  let hd : 2 < |Matrix.trace d.val| := representedAxis_hyperbolic G u g hDeck
  have hQ : range (conjugateAxis (conjugator d hd)) = i.val :=
    (representedAxis_range_eq G u g hd hDeck).symm.trans hu
  obtain ⟨s,hs,hU⟩ := wallOutside_coordinateSign C o ho i d hd hQ
  obtain ⟨N,hN⟩ := cyclicRadialCylinderHomeomorph d hd s hs (Ioi 0) U hU
  obtain ⟨F,hF⟩ := actual_wallOutside_quotient_homeomorph G C hInv hc hconv hgeo o ho i u hu
  let E := F.symm.trans N
  refine ⟨hd,E,fun x => ?_⟩
  have he : F (imageProjection (OrbitSurface.projection K) U x) =
      imageProjection (OrbitSurface.projection G) U x := Subtype.ext (hF x)
  change (N (F.symm (imageProjection (OrbitSurface.projection G) U x))).2 = _
  rw [← he,F.symm_apply_apply]
  exact (hN x).2

end WP.Geometry.HyperbolicModel.ConvexDomain
