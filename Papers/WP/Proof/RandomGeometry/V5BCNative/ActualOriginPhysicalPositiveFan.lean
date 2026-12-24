import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveKleinFan
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginKleinFaceClassification

/-! The canonical ordering for positive finite-site faces is transported from an actual
ideal anchor, with the two-contact edge case retained. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

namespace WP.V5.Brownian.BC

private def finiteKleinAbscissa (u : ℂ) : ℝ := u.re / (1 - u.im)

private theorem finiteKleinIdeal_abscissa (u : ℂ) (hu : ‖u‖ = 1) (hNe : u ≠ Complex.I) :
    finiteKleinIdeal (finiteKleinAbscissa u) = u := by
  have hNorm : u.re ^ 2 + u.im ^ 2 = 1 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hu
    rw [Complex.sq_norm,Complex.normSq_apply] at h
    simpa only [pow_two,one_mul] using h
  have hL : u.im < 1 := by
    apply lt_of_le_of_ne ((Complex.im_le_norm u).trans_eq hu)
    intro h
    have hRe : u.re = 0 := by nlinarith only [hNorm,h]
    exact hNe (Complex.ext (hRe.trans Complex.I_re.symm) (h.trans Complex.I_im.symm))
  have hD : 0 < 1 - u.im := sub_pos.mpr hL
  let x := finiteKleinAbscissa u
  have hR : 1 + x ^ 2 = 2 / (1 - u.im) := by
    dsimp only [x,finiteKleinAbscissa]
    field_simp [hD.ne']
    nlinarith only [hNorm]
  apply Complex.ext
  · change 2 * x / (1 + x ^ 2) = u.re
    rw [hR]
    dsimp only [x,finiteKleinAbscissa]
    field_simp [hD.ne']
  · change (x ^ 2 - 1) / (1 + x ^ 2) = u.im
    have he : (x ^ 2 - 1) / (1 + x ^ 2) = 1 - 2 / (1 + x ^ 2) := by
      field_simp [show 1 + x ^ 2 ≠ 0 by positivity]
      ring
    rw [he,hR]
    field_simp [hD.ne']
    ring

private theorem klein_image_hull_closed (g : GL (Fin 2) ℝ) (S : Set ℂ)
    (hS : ∀ u ∈ S, ‖u‖ ≤ 1) :
    kleinAction g '' convexHull ℝ S ⊆ convexHull ℝ (kleinAction g '' S) := by
  let D := closedBall (0 : ℂ) 1
  apply fractionalAffine_image_convexHull_subset (kleinActionNumer g) (kleinActionDenom g)
    (kleinActionNumer_combo g) (kleinActionDenom_combo g) D (convex_closedBall _ _) _ S ?_
  · intro u hu
    exact kleinActionDenom_pos_closed g u (by simpa [D,mem_closedBall,dist_zero_right] using hu)
  · intro u hu
    simpa [D,mem_closedBall,dist_zero_right] using hS u hu

/-- Physical abscissas of the positive face after sending the selected true contact to infinity. -/
def actualOriginPositiveFanAbscissas (Q : SL(2, ℝ)) (C : Set ℂ) : Set ℝ :=
  let J := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)⁻¹
  finiteKleinAbscissa '' ((J '' C) \ {Complex.I})

set_option maxHeartbeats 2500000 in
-- The two projective hull transports retain the original face and true ideal vertices.
/-- Every finite point of an actual finite ideal contact hull is on its two-contact edge or in
an actual anchored triangle of consecutive contacts. Every returned triangle is inside that hull. -/
theorem actual_origin_positive_contact_polygon_fan (C : Set ℂ) (hC : C.Finite)
    (hUnit : ∀ u ∈ C, ‖u‖ = 1) (Q : SL(2, ℝ))
    (hAnchor : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I ∈ C)
    (q : ℂ) (hq : ‖q‖ < 1) (hqC : q ∈ convexHull ℝ C) :
    let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    let v := kleinAction g Complex.I
    let E := actualOriginPositiveFanAbscissas Q C
    (∃ u ∈ C, u ≠ v ∧ C = {u,v} ∧ q ∈ convexHull ℝ ({u,v} : Set ℂ)) ∨
    (∃ a b : ℝ, AdjacentKleinFanPair E a b ∧
      let A := kleinAction g (finiteKleinIdeal a)
      let B := kleinAction g (finiteKleinIdeal b)
      A ∈ C ∧ B ∈ C ∧ 0 < orient A B v ∧ q ∈ convexHull ℝ ({A,B,v} : Set ℂ) ∧
      convexHull ℝ ({A,B,v} : Set ℂ) ⊆ convexHull ℝ C) := by
  intro g v E
  let J := kleinAction g⁻¹
  let K := kleinAction g
  let S := J '' C
  have hEq (x : ℂ) (hx : ‖x‖ ≤ 1) : K (J x) = x :=
    kleinAction_inv_closedDisk g⁻¹ (by simpa only [mem_closedBall,dist_zero_right] using hx)
  have hvJ : J v = Complex.I := kleinAction_inv_closedDisk g (by simp [mem_closedBall])
  have hE : E.Finite := ((hC.image J).subset sdiff_subset).image finiteKleinAbscissa
  have hS : S = insert Complex.I (finiteKleinIdeal '' E) := by
    ext u
    constructor
    · rintro ⟨x,hx,rfl⟩
      by_cases hX : J x = Complex.I
      · exact Or.inl hX
      · apply Or.inr
        have hXn : ‖J x‖ = 1 :=
          (kleinAction_norm_one_iff g⁻¹ (hUnit x hx).le).mpr (hUnit x hx)
        refine ⟨finiteKleinAbscissa (J x),⟨J x,⟨⟨x,hx,rfl⟩,hX⟩,rfl⟩,?_⟩
        exact finiteKleinIdeal_abscissa _ hXn hX
    · rintro (rfl | ⟨x,⟨u,⟨hu,huNe⟩,rfl⟩,rfl⟩)
      · exact ⟨v,hAnchor,hvJ⟩
      · obtain ⟨y,hy,rfl⟩ := hu
        have hYn : ‖J y‖ = 1 :=
          (kleinAction_norm_one_iff g⁻¹ (hUnit y hy).le).mpr (hUnit y hy)
        exact ⟨y,hy,(finiteKleinIdeal_abscissa _ hYn huNe).symm⟩
  have hHull : J q ∈ convexHull ℝ (insert Complex.I (finiteKleinIdeal '' E)) := by
    rw [←hS]
    exact klein_image_hull_closed g⁻¹ C (fun u hu => (hUnit u hu).le) ⟨q,hqC,rfl⟩
  have hJq : ‖J q‖ < 1 := by
    have h := kleinAction_mem_ball g⁻¹ (show q ∈ ball (0 : ℂ) 1 by simpa using hq)
    simpa only [mem_ball,dist_zero_right] using h
  have hK : K '' S = C := by
    ext x
    constructor
    · rintro ⟨u,⟨y,hy,rfl⟩,rfl⟩
      rwa [hEq y (hUnit y hy).le]
    · intro hx
      exact ⟨J x,⟨x,hx,rfl⟩,hEq x (hUnit x hx).le⟩
  by_cases hTwo : ∃ l ∈ E, ∃ t ∈ E, l < t
  · obtain ⟨a,b,hAdj,hAB⟩ := finite_ideal_contact_fan_cover E hE hTwo (J q) hJq hHull
    let T : Set ℂ := {finiteKleinIdeal a,finiteKleinIdeal b,Complex.I}
    have hT : ∀ u ∈ T, ‖u‖ ≤ 1 := by
      rintro _ (rfl | rfl | rfl)
      · exact (finiteKleinIdeal_norm _).le
      · exact (finiteKleinIdeal_norm _).le
      · simp
    have hAB' := klein_image_hull_closed g T hT ⟨J q,hAB,rfl⟩
    change K (J q) ∈ convexHull ℝ (K '' T) at hAB'
    rw [hEq q hq.le] at hAB'
    have hImg : K '' T = {K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} := by
      simp only [T,image_insert_eq,image_singleton]
      rfl
    rw [hImg] at hAB'
    have hActual : ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),v} : Set ℂ) ⊆ C := by
      rw [←hImg,←hK]
      apply image_mono
      intro u hu
      rw [hS]
      rcases hu with rfl | rfl | rfl
      · exact Or.inr ⟨a,hAdj.1,rfl⟩
      · exact Or.inr ⟨b,hAdj.2.1,rfl⟩
      · exact Or.inl rfl
    have hPos : 0 < orient (K (finiteKleinIdeal a)) (K (finiteKleinIdeal b)) v := by
      have he := (kleinAction_orient_sign_closed g _ _ Complex.I
        (finiteKleinIdeal_norm a).le (finiteKleinIdeal_norm b).le (by simp)).1
      rw [show g.val.det = 1 from Q.det_coe,one_pow,one_mul] at he
      apply he.mpr
      rw [orient_finiteIdeal_pair_infty]
      exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hAdj.2.2.1)) (by positivity)
    exact Or.inr ⟨a,b,hAdj,hActual (Or.inl rfl),hActual (Or.inr (Or.inl rfl)),hPos,
      hAB',convexHull_mono hActual⟩
  · have hNe : E.Nonempty := by
      by_contra hNo
      have he := Set.not_nonempty_iff_eq_empty.mp hNo
      rw [he,image_empty,insert_empty_eq,convexHull_singleton] at hHull
      exact hJq.ne ((mem_singleton_iff.mp hHull : J q = Complex.I) ▸ Complex.norm_I)
    obtain ⟨a,ha⟩ := hNe
    have hSingle : E = {a} := by
      ext x
      constructor
      · intro hx
        apply mem_singleton_iff.mpr
        rcases lt_trichotomy x a with h | h | h
        · exact (hTwo ⟨x,hx,a,ha,h⟩).elim
        · exact h
        · exact (hTwo ⟨a,ha,x,hx,h⟩).elim
      · rintro rfl
        exact ha
    let A := K (finiteKleinIdeal a)
    have hC' : C = {A,v} := by
      rw [←hK,hS,hSingle,image_singleton,image_insert_eq,image_singleton]
      exact pair_comm _ _
    have hA : A ≠ v := by
      intro he
      have hi := kleinAction_injOn_closedDisk g
        (show finiteKleinIdeal a ∈ closedBall (0 : ℂ) 1 by
          simp [mem_closedBall,finiteKleinIdeal_norm])
        (show Complex.I ∈ closedBall (0 : ℂ) 1 by simp [mem_closedBall]) he
      exact finiteKleinIdeal_ne_infty a hi
    exact Or.inl ⟨A,hC'.symm ▸ Or.inl rfl,hA,hC',hC' ▸ hqC⟩

private theorem finiteKleinAbscissa_finiteKleinIdeal (x : ℝ) :
    finiteKleinAbscissa (finiteKleinIdeal x) = x := by
  have hD : 0 < 1 + x^2 := by positivity
  dsimp only [finiteKleinAbscissa,finiteKleinIdeal]
  field_simp [hD.ne']
  ring

/-- The actual fan abscissas recover exactly the other ideal corners in
the physically normalized anchor frame. -/
theorem actual_origin_positive_fan_abscissa_mem_iff (Q : SL(2, ℝ)) (C : Set ℂ)
    (hUnit : ∀ u ∈ C, ‖u‖ = 1) (x : ℝ) :
    x ∈ actualOriginPositiveFanAbscissas Q C ↔
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) (finiteKleinIdeal x) ∈ C := by
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let J := kleinAction G⁻¹
  let K := kleinAction G
  constructor
  · rintro ⟨w,⟨⟨u,hu,rfl⟩,hw⟩,rfl⟩
    have hN : ‖J u‖ = 1 :=
      (kleinAction_norm_one_iff G⁻¹ (hUnit u hu).le).mpr (hUnit u hu)
    rw [finiteKleinIdeal_abscissa (J u) hN hw]
    change K (J u) ∈ C
    rw [show K (J u) = u from kleinAction_inv_closedDisk G⁻¹ (by simpa using (hUnit u hu).le)]
    exact hu
  · intro hx
    have hj : J (K (finiteKleinIdeal x)) = finiteKleinIdeal x :=
      kleinAction_inv_closedDisk G (by simpa using (finiteKleinIdeal_norm x).le)
    refine ⟨finiteKleinIdeal x,⟨⟨K (finiteKleinIdeal x),hx,hj⟩,finiteKleinIdeal_ne_infty x⟩,?_⟩
    exact finiteKleinAbscissa_finiteKleinIdeal x

/-- Removing the one actual ideal anchor gives exactly the finite abscissa set,
with bijective recovery of the original true ideal corners. -/
theorem actual_origin_positive_fan_abscissas_equiv_other_corners (Q : SL(2, ℝ)) (C : Set ℂ)
    (hUnit : ∀ u ∈ C, ‖u‖ = 1) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    Nonempty (↥(actualOriginPositiveFanAbscissas Q C) ≃ ↥(C \ {K Complex.I})) := by
  intro K
  let G := Matrix.SpecialLinearGroup.mapGL ℝ Q
  let f (x : ↥(actualOriginPositiveFanAbscissas Q C)) : ↥(C \ {K Complex.I}) :=
    ⟨K (finiteKleinIdeal x),
      (actual_origin_positive_fan_abscissa_mem_iff Q C hUnit x).mp x.property,
      fun he => finiteKleinIdeal_ne_infty x
        (kleinAction_injOn_closedDisk G
        (by simpa using (finiteKleinIdeal_norm x).le) (by simp) he)⟩
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩⟩
  · intro a b he
    have he₀ := congrArg Subtype.val he
    have he₁ := kleinAction_injOn_closedDisk G (by simpa using (finiteKleinIdeal_norm a).le)
      (by simpa using (finiteKleinIdeal_norm b).le) he₀
    apply Subtype.ext
    simpa only [finiteKleinAbscissa_finiteKleinIdeal] using (congrArg finiteKleinAbscissa he₁)
  · intro u
    let w := kleinAction G⁻¹ u
    have hInv : K w = u :=
      kleinAction_inv_closedDisk G⁻¹ (by simpa using (hUnit u u.property.1).le)
    have hw : ‖w‖ = 1 :=
      (kleinAction_norm_one_iff G⁻¹ (hUnit u u.property.1).le).mpr (hUnit u u.property.1)
    have hwI : w ≠ Complex.I := by
      intro he
      exact u.property.2 (by rw [←hInv,he]; rfl)
    let a := finiteKleinAbscissa w
    have hA : a ∈ actualOriginPositiveFanAbscissas Q C := ⟨w,⟨⟨u,u.property.1,rfl⟩,hwI⟩,rfl⟩
    refine ⟨⟨a,hA⟩,Subtype.ext ?_⟩
    change K (finiteKleinIdeal a) = u
    rw [finiteKleinIdeal_abscissa w hw hwI,hInv]

end WP.V5.Brownian.BC
