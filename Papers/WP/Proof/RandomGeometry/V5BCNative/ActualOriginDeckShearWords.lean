import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLiftedFanRoutes
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginOrientedIdealFrame
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPhysicalTriangleCorners

/-! An actual path between genuine lifted physical triangles reads a finite
word in oriented turns and the original logarithmic shears. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

namespace WP.V5.Brownian.BC

/-- A true oriented frame reads its three ideal points in cyclic order. -/
def ActualOriginIdealTripleFrame (Q : SL(2, ℝ)) (a b c : ℂ) : Prop :=
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  K Complex.I = a ∧ K (finiteKleinIdeal 0) = b ∧ K (finiteKleinIdeal 1) = c

private theorem actual_origin_ideal_triple_frame_turn (Q : SL(2, ℝ)) (a b c : ℂ)
    (h : ActualOriginIdealTripleFrame Q a b c) :
    ActualOriginIdealTripleFrame (Q * actualOriginIdealCyclicTurn) b c a := by
  have hr := actual_origin_ideal_cyclic_turn_vertices
  unfold ActualOriginIdealTripleFrame at h ⊢
  refine ⟨?_,?_,?_⟩
  · rw [slKleinAction_mul_closed _ _ (by simp),hr.1]
    exact h.2.1
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 0).le),hr.2.1]
    exact h.2.2
  · rw [slKleinAction_mul_closed _ _ (by simpa using (finiteKleinIdeal_norm 1).le),hr.2.2]
    exact h.1

/-- A cyclic permutation of a true ideal triple is a literal power of its frame turn. -/
theorem actual_origin_ideal_triple_frame_rotate (Q : SL(2, ℝ)) (a b c x y z : ℂ)
    (h : ActualOriginIdealTripleFrame Q a b c)
    (hCyclic : (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = a ∧ z = b)) :
    ∃ m : Fin 3, ActualOriginIdealTripleFrame (Q * actualOriginIdealCyclicTurn ^ m.val) x y z := by
  rcases hCyclic with ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ | ⟨hx,hy,hz⟩ <;>
    subst x <;> subst y <;> subst z
  · exact ⟨0,by simpa only [Fin.val_zero,pow_zero,mul_one] using h⟩
  · exact ⟨1,by simpa only [Fin.val_one,pow_one] using
      actual_origin_ideal_triple_frame_turn Q a b c h⟩
  · refine ⟨2,?_⟩
    change ActualOriginIdealTripleFrame (Q * actualOriginIdealCyclicTurn ^ 2) c a b
    rw [pow_two,←mul_assoc]
    exact actual_origin_ideal_triple_frame_turn _ b c a
      (actual_origin_ideal_triple_frame_turn Q a b c h)

private theorem actual_origin_ideal_pole_rep_exists (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ M : SL(2, ℝ), originKleinPole M = u := by
  obtain ⟨Q,hQ⟩ := actual_klein_ideal_frame_exists u hu
  exact ⟨Q⁻¹,by rw [originKleinPole_eq_actual_ideal_point,inv_inv,hQ]⟩

/-- One actual marked side transition has a start turn, its original real
shear and an end turn, with no further parameter. -/
def actualOriginPhysicalSideWord (w : Fin 3 × ℝ × Fin 3) : SL(2, ℝ) :=
  actualOriginIdealCyclicTurn ^ w.1.val * actualOriginShearTransition w.2.1 *
    actualOriginIdealCyclicTurn ^ w.2.2.val

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

private theorem actual_origin_lifted_step_frame_word (t u : ActualOriginLiftedFanCell S i)
    (hStep : ActualOriginLiftedFanStep S i t u) (Q : SL(2, ℝ))
    (hQ : ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
      (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2)) :
    ∃ w : Fin 3 × ℝ × Fin 3, ActualOriginIdealTripleFrame (Q * actualOriginPhysicalSideWord w)
      (actualOriginLiftedFanVertex S i u 0) (actualOriginLiftedFanVertex S i u 1)
      (actualOriginLiftedFanVertex S i u 2) := by
  let v := actualOriginLiftedFanVertex S i t
  let w := actualOriginLiftedFanVertex S i u
  obtain ⟨_,a,b,c,d,hABC,hBAD,hHull,hHull',_⟩ := hStep
  have hv := actual_origin_lifted_fan_vertex_geometry S i t
  have hw := actual_origin_lifted_fan_vertex_geometry S i u
  have h₁ := actual_origin_equal_oriented_triangle_hulls_cyclic (v 0) (v 1) (v 2) a b c
    hv.2 hABC hHull
  have h₂ := actual_origin_equal_oriented_triangle_hulls_cyclic (w 0) (w 1) (w 2) b a d
    hw.2 hBAD hHull'
  have h₂' := actual_origin_equal_oriented_triangle_hulls_cyclic b a d (w 0) (w 1) (w 2)
    hBAD hw.2 hHull'.symm
  have hAn : ‖a‖ = 1 := by rcases h₁ with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩ <;> exact hv.1 _
  have hBn : ‖b‖ = 1 := by rcases h₁ with ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ | ⟨_,rfl,_⟩ <;> exact hv.1 _
  have hCn : ‖c‖ = 1 := by rcases h₁ with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact hv.1 _
  have hDn : ‖d‖ = 1 := by rcases h₂ with ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> exact hw.1 _
  obtain ⟨p,hP⟩ := actual_origin_ideal_triple_frame_rotate Q _ _ _ a b c hQ h₁
  obtain ⟨A,rfl⟩ := actual_origin_ideal_pole_rep_exists a hAn
  obtain ⟨B,rfl⟩ := actual_origin_ideal_pole_rep_exists b hBn
  obtain ⟨C,rfl⟩ := actual_origin_ideal_pole_rep_exists c hCn
  obtain ⟨D,rfl⟩ := actual_origin_ideal_pole_rep_exists d hDn
  let s := actualOriginPhysicalShear A B C D
  have hQ' := actual_origin_opposite_ideal_frame_eq_physical_shear
    (Q * actualOriginIdealCyclicTurn ^ p.val) A B C D hBAD hP.1 hP.2.1 hP.2.2
  obtain ⟨q,hQ''⟩ := actual_origin_ideal_triple_frame_rotate
    ((Q * actualOriginIdealCyclicTurn ^ p.val) * actualOriginShearTransition s)
    _ _ _ _ _ _ hQ' h₂'
  exact ⟨(p,s,q),by simpa only [actualOriginPhysicalSideWord,mul_assoc] using hQ''⟩

/-- A finite sequence of actual side crossings develops a frame through
any exact word readout for each of its actual neighboring triangles. -/
theorem actual_origin_lifted_route_develop_word {T : Type*} (word : T → SL(2, ℝ))
    (step : ∀ t u : ActualOriginLiftedFanCell S i, ActualOriginLiftedFanStep S i t u →
      ∀ Q : SL(2, ℝ), ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
        (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2) →
      ∃ w : T, ActualOriginIdealTripleFrame (Q * word w) (actualOriginLiftedFanVertex S i u 0)
        (actualOriginLiftedFanVertex S i u 1) (actualOriginLiftedFanVertex S i u 2))
    (t u : ActualOriginLiftedFanCell S i)
    (hRoute : Relation.ReflTransGen (ActualOriginLiftedFanStep S i) t u) (Q : SL(2, ℝ))
    (hQ : ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
      (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2)) :
    ∃ W : List T, ActualOriginIdealTripleFrame (Q * (W.map word).prod)
      (actualOriginLiftedFanVertex S i u 0) (actualOriginLiftedFanVertex S i u 1)
      (actualOriginLiftedFanVertex S i u 2) := by
  induction hRoute with
  | refl => exact ⟨[],by simpa only [List.map_nil,List.prod_nil,mul_one] using hQ⟩
  | @tail v u hPrev hStep ih =>
    obtain ⟨W,hW⟩ := ih
    obtain ⟨w,hw⟩ := step v u hStep _ hW
    refine ⟨W++[w],?_⟩
    simpa only [List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,
      List.prod_nil,mul_one,mul_assoc] using hw

/-- A finite sequence of true side readouts develops a frame from a
physical base triangle to a target actual lifted triangle. -/
theorem actual_origin_lifted_route_frame_word (t u : ActualOriginLiftedFanCell S i)
    (hRoute : Relation.ReflTransGen (ActualOriginLiftedFanStep S i) t u) (Q : SL(2, ℝ))
    (hQ : ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
      (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2)) :
    ∃ W : List (Fin 3 × ℝ × Fin 3),
      ActualOriginIdealTripleFrame (Q * (W.map actualOriginPhysicalSideWord).prod)
        (actualOriginLiftedFanVertex S i u 0) (actualOriginLiftedFanVertex S i u 1)
        (actualOriginLiftedFanVertex S i u 2) :=
  actual_origin_lifted_route_develop_word S i actualOriginPhysicalSideWord
    (actual_origin_lifted_step_frame_word S i) t u hRoute Q hQ

/-- A literal local transition readout gives a common oriented frame for
the corresponding finite word of every original deck matrix. -/
theorem actual_origin_deck_eq_lifted_develop_word {T : Type*} (word : T → SL(2, ℝ))
    (step : ∀ t u : ActualOriginLiftedFanCell S i, ActualOriginLiftedFanStep S i t u →
      ∀ Q : SL(2, ℝ), ActualOriginIdealTripleFrame Q (actualOriginLiftedFanVertex S i t 0)
        (actualOriginLiftedFanVertex S i t 1) (actualOriginLiftedFanVertex S i t 2) →
      ∃ w : T, ActualOriginIdealTripleFrame (Q * word w) (actualOriginLiftedFanVertex S i u 0)
        (actualOriginLiftedFanVertex S i u 1) (actualOriginLiftedFanVertex S i u 2))
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (t : ActualOriginQuotientFanCell S i) :
    ∃ Q : SL(2, ℝ), ∀ g : S.lift.group, ∃ W : List T,
      let M := (W.map word).prod
      (g : SL(2, ℝ)) = Q*M*Q⁻¹ ∨ (g : SL(2, ℝ)) = -(Q*M*Q⁻¹) := by
  let v := actualOriginLiftedFanVertex S i (t,1)
  have hv := actual_origin_lifted_fan_vertex_geometry S i (t,1)
  obtain ⟨Q,hQ⟩ := actual_origin_oriented_ideal_frame_exists (v 0) (v 1) (v 2)
    (hv.1 0) (hv.1 1) (hv.1 2) hv.2
  refine ⟨Q,?_⟩
  intro g
  have hRoute := actual_origin_lifted_fan_side_routes S i hf (t,1) (t,g)
  obtain ⟨W,hW⟩ := actual_origin_lifted_route_develop_word S i word step (t,1) (t,g) hRoute Q hQ
  let M := (W.map word).prod
  let H := (g : SL(2, ℝ))
  let V := actualOriginQuotientFanFrame S i t
  have hMove (k : Fin 3) : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H) (v k) =
      actualOriginLiftedFanVertex S i (t,g) k := by
    have hx : actualOriginLiftedFanFrame S i (t,1) = V := by
      simp only [actualOriginLiftedFanFrame,Subgroup.coe_one,one_mul,V]
    let a := (actualOriginQuotientFanPair S i t).1
    let b := (actualOriginQuotientFanPair S i t).2
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ H)
      (actualOriginLiftedFanVertex S i (t,1) k) = _
    unfold actualOriginLiftedFanVertex
    rw [hx]
    fin_cases k
    · exact (slKleinAction_mul_closed H V (show finiteKleinIdeal a ∈ closedBall 0 1 by
        simpa using (finiteKleinIdeal_norm a).le)).symm
    · exact (slKleinAction_mul_closed H V (show finiteKleinIdeal b ∈ closedBall 0 1 by
        simpa using (finiteKleinIdeal_norm b).le)).symm
    · exact (slKleinAction_mul_closed H V (show Complex.I ∈ closedBall 0 1 by simp)).symm
  have hq' : ActualOriginIdealTripleFrame (H*Q) (actualOriginLiftedFanVertex S i (t,g) 0)
      (actualOriginLiftedFanVertex S i (t,g) 1) (actualOriginLiftedFanVertex S i (t,g) 2) := by
    unfold ActualOriginIdealTripleFrame
    refine ⟨?_,?_,?_⟩
    · rw [slKleinAction_mul_closed H Q (by simp),hQ.1,hMove]
    · rw [slKleinAction_mul_closed H Q (by simpa using (finiteKleinIdeal_norm 0).le),hQ.2.1,hMove]
    · rw [slKleinAction_mul_closed H Q (by simpa using (finiteKleinIdeal_norm 1).le),hQ.2.2,hMove]
  have hEq := actual_origin_ideal_three_point_frame_unique (Q*M) (H*Q)
    (hW.1.trans hq'.1.symm) (hW.2.1.trans hq'.2.1.symm) (hW.2.2.trans hq'.2.2.symm)
  refine ⟨W,?_⟩
  rcases hEq with h | h
  · left
    calc
      H = H * Q * Q⁻¹ := by group
      _ = Q * M * Q⁻¹ := by rw [h]
  · right
    calc
      H = H * Q * Q⁻¹ := by group
      _ = -(Q * M * Q⁻¹) := by rw [h,neg_mul]

/-- Each original deck transformation is conjugate, up to SL sign, to a
finite word read from actual true physical seam crossings. -/
theorem actual_origin_deck_eq_shear_frame_word
    (hf : let _ := S.discrete
          let _ := S.free
          OrbitSurface.area S.lift.group univ ≠ ⊤)
    (t : ActualOriginQuotientFanCell S i) :
    ∃ Q : SL(2, ℝ), ∀ g : S.lift.group, ∃ W : List (Fin 3 × ℝ × Fin 3),
      let M := (W.map actualOriginPhysicalSideWord).prod
      (g : SL(2, ℝ)) = Q*M*Q⁻¹ ∨ (g : SL(2, ℝ)) = -(Q*M*Q⁻¹) :=
  actual_origin_deck_eq_lifted_develop_word S i actualOriginPhysicalSideWord
    (actual_origin_lifted_step_frame_word S i) hf t

end WP.V5.Brownian.BC
