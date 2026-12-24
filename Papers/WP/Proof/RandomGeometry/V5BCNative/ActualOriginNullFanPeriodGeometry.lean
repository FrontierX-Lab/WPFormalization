import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginProjectedNullDisjoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFiniteNullFans

/-! The physical retained primitive translates the original finite ideal
coordinates by an integral period, and the whole true null hull by the
same deck action. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

private theorem klein_ideal_unipotent_real_translate (x t : ℝ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (unipotent t)) (finiteKleinIdeal x) =
      finiteKleinIdeal (x + t) := by
  let L : SL(2, ℝ) := ⟨!![0,-1;1,-x],by norm_num [Matrix.det_fin_two]⟩
  have hL₀ : L 1 0 = 1 := rfl
  have hL₁ : L 1 1 = -x := rfl
  have hP : originKleinPole L = finiteKleinIdeal x := by
    rw [originPole_eq_finiteKleinIdeal L (by norm_num [hL₀]),hL₀,hL₁,div_one,neg_neg]
  have hp := originKleinPole_precompose (unipotent t) L
  rw [hP] at hp
  let N := L * (unipotent t)⁻¹
  have hN₀ : N 1 0 = 1 := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  have hN₁ : N 1 1 = -(x + t) := by
    norm_num [N,L,unipotent,Matrix.SpecialLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.SL2_inv_expl,Matrix.mul_apply,Fin.sum_univ_two]
  rw [←hp,originPole_eq_finiteKleinIdeal N (by norm_num [hN₀]),hN₀,hN₁,div_one,neg_neg]

/-- Exact translation of an original finite ideal coordinate by a true
integer power of the retained primitive, for either sign of its lift. -/
theorem actual_retained_primitive_zpow_translates_ideal (Q f : SL(2, ℝ))
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) (m : ℤ) (x : ℝ) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f ^ m)) (K (finiteKleinIdeal x)) =
      K (finiteKleinIdeal (x + (m : ℝ))) := by
  intro K
  let R := inFrame Q (f ^ m)
  have hMul : f ^ m * Q = Q * R := by dsimp only [R,inFrame]; group
  have hX : finiteKleinIdeal x ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,finiteKleinIdeal_norm]
  have hShape : R = unipotent (m : ℝ) ∨ R = -unipotent (m : ℝ) := by
    simpa only [R,mul_one] using signed_inFrame_zpow_in_cusp_frame Q f 1 one_ne_zero hQ m
  have hP : (QuotientGroup.mk R : PSL2) = QuotientGroup.mk (unipotent (m : ℝ)) := by
    rcases hShape with h | h
    · rw [h]
    · rw [h,projective_class_neg_eq]
  rw [←slKleinAction_mul_closed _ _ hX,hMul,slKleinAction_mul_closed _ _ hX,
    slKleinAction_eq_of_mk_eq_closed _ _ hP hX,klein_ideal_unipotent_real_translate]

/-- The closed Klein triangle of a true fan, in the original physical frame. -/
def actualOriginFramedFanTriangle (Q : SL(2, ℝ)) (a b : ℝ) : Set ℂ :=
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  convexHull ℝ ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ)

/-- The exact null fan triangle, including its original physical sides,
is moved by the same integer deck translation as its two finite contacts. -/
theorem actual_origin_null_fan_triangle_zpow (Q f : SL(2, ℝ))
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) (a b : ℝ) (m : ℤ) :
    kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f ^ m)) '' actualOriginFramedFanTriangle Q a b =
      actualOriginFramedFanTriangle Q (a + (m : ℝ)) (b + (m : ℝ)) := by
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  let T : Set ℂ := {K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I}
  have hT : T ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ (rfl | rfl | rfl)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm a).le)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm b).le)
    · exact kleinAction_maps_closedDisk _ (by simp)
  have hFixedPower := WP.Geometry.HyperbolicDirichlet.framed_parabolic_klein_pole_fixed Q
    (f ^ m) ((m : ℝ) * 1) (signed_inFrame_zpow_in_cusp_frame Q f 1 one_ne_zero hQ m)
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f ^ m)) '' convexHull ℝ T = _
  rw [kleinAction_image_convexHull_closed_exact _ _ hT]
  change convexHull ℝ (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (f ^ m)) ''
    ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ)) = _
  rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
    actual_retained_primitive_zpow_translates_ideal Q f hQ m a,
    actual_retained_primitive_zpow_translates_ideal Q f hQ m b,hFixedPower]
  rfl

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- The actual ideal contact set of a supporting null plane consists of
its cusp pole and all exactly contacting positive poles in its frame. -/
theorem actual_origin_null_contact_set_eq_fan_vertices
    (P Q : SL(2, ℝ)) (p : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1) (r : ℝ) (hr : 0 < r) :
    let W := originKleinBoundaryWeight Γ P
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (v * star u).re)} =
      insert v ((K ∘ finiteKleinIdeal) '' E) := by
  intro W K v E hMaj
  have hv : ‖v‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSelf : (v * star v).re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv,one_pow]
  ext u
  constructor
  · rintro ⟨hu,hContact⟩
    by_cases hZero : W u = 0
    · have hEq := (mul_eq_zero.mp (hContact.symm.trans hZero)).resolve_left hr.ne'
      exact Or.inl (actual_null_ideal_eq_of_zero v u hv hu hEq)
    · have hPos : 0 < W u := lt_of_le_of_ne (originKleinBoundaryWeight_nonneg Γ P u) (Ne.symm hZero)
      obtain ⟨a,ha,he⟩ :=
        actual_origin_null_positive_contact_coordinate Γ P Q p hp hP r u hPos hContact
      exact Or.inr ⟨a,ha,he.symm⟩
  · rintro (rfl | ⟨a,ha,rfl⟩)
    · have hM := hMaj v hv
      change ‖v‖ = 1 ∧ W v = r * (1 - (v * star v).re)
      rw [hSelf,sub_self,mul_zero] at hM ⊢
      exact ⟨hv,hM.antisymm (originKleinBoundaryWeight_nonneg Γ P v)⟩
    · have h := actual_origin_null_fan_site_contact Γ P Q p hp hP r a ha
      exact ⟨h.1,h.2.1⟩

/-- Every finite point of an actual null hull projects to a canonical period
triangle of one of the original retained cusp labels. -/
theorem actual_origin_labelled_null_hull_projects_to_period_triangle
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)
    (f : S.lift.group) (Q : SL(2, ℝ)) (r : ℝ) (hr : 0 < r)
    (hf : f ∈ primitiveParabolics S.lift.group)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) (z : ℍ) :
    let Γ := S.lift.group
    let P := S.atlas.scaling (S.labels i)
    let W := originKleinBoundaryWeight Γ P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    klein z ∈ convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (v * star u).re)} →
    ∃ (j : Fin n) (s a b : ℝ) (w : ℍ),
      let A := S.atlas.scaling (S.labels j)
      let E := actualOriginNullContactAbscissas Γ P A s
      let v' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I
      j ≠ i ∧ 0 < s ∧ (∀ u : ℂ, ‖u‖ = 1 → W u ≤ s * (1 - (v' * star u).re)) ∧
      a ∈ E ∧ b ∈ E ∧ a < b ∧ (∀ u ∈ E, ¬ (a < u ∧ u < b)) ∧ a ∈ Ico (0 : ℝ) 1 ∧
      klein w ∈ actualOriginFramedFanTriangle A a b ∧
      OrbitSurface.projection Γ w = OrbitSurface.projection Γ z := by
  intro Γ P W v hMaj hHull
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hNe := actual_origin_null_contact_abscissas_nonempty_of_hull Γ P Q r hr
    (klein z) (klein_norm_lt_one z) hHull
  obtain ⟨j,g,s,hji,hs,hMajA,hNeA,hPole,hRatio,hContacts⟩ :=
    actual_origin_null_face_from_retained_label S i f Q r hf hQ hMaj hNe
  let A := S.atlas.scaling (S.labels j)
  let B := (g : SL(2, ℝ)) * A
  let G := Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A)
  let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = s * (1 - (K Complex.I * star u).re)}
  let D := {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (K' Complex.I * star u).re)}
  let fA := S.atlas.generator (S.labels j)
  have hA := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hDFin (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ r * (1 - (K' Complex.I * star u).re) := by
    have h := hMaj u hu
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) Complex.I = v at hPole
    rwa [show K' Complex.I = v from hPole]
  have hGeom : kleinAction G '' C = D := by
    change kleinAction G ''
      {u : ℂ | ‖u‖ = 1 ∧ W u = s * (1 - (K Complex.I * star u).re)} = D
    rw [actual_origin_null_contact_set_eq_fan_vertices Γ P A p hp hP s hs hMajA]
    change _ = {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (K' Complex.I * star u).re)}
    rw [actual_origin_null_contact_set_eq_fan_vertices Γ P B p hp hP r hr hDFin,hContacts]
    rw [image_insert_eq,image_image]
    have hComp (u : ℂ) (hu : ‖u‖ ≤ 1) : kleinAction G (K u) = K' u :=
      (slKleinAction_mul_closed (g : SL(2, ℝ)) A (by simpa using hu)).symm
    rw [hComp Complex.I (by simp)]
    congr 1
    apply image_congr
    intro t _
    exact hComp (finiteKleinIdeal t) (finiteKleinIdeal_norm _).le
  have hCD : C ⊆ closedBall (0 : ℂ) 1 := fun u hu => by
    rw [mem_closedBall,dist_zero_right,hu.1]
  have hzD : klein z ∈ convexHull ℝ D := by
    change klein z ∈ convexHull ℝ
      {u : ℂ | ‖u‖ = 1 ∧ W u = r * (1 - (K' Complex.I * star u).re)}
    rwa [show K' Complex.I = v from hPole]
  rw [←hGeom,←kleinAction_image_convexHull_closed_exact G C hCD] at hzD
  obtain ⟨q,hqC,hqz⟩ := hzD
  let t := g⁻¹ • z
  have htq : klein t = q := by
    apply kleinAction_injOn_closedDisk G (by simpa using (klein_norm_lt_one t).le)
      (convexHull_min hCD (convex_closedBall _ _) hqC)
    rw [kleinAction_klein,hqz]
    exact congrArg klein (smul_inv_smul g z)
  have htC : klein t ∈ convexHull ℝ C := htq ▸ hqC
  obtain ⟨a,b,ha,hb,hab,hAdj,hTri⟩ :=
    actual_origin_null_contact_hull_fan_cover Γ P A p fA hp hP hA s hs
      (klein t) (klein_norm_lt_one t) htC
  have hPeriod := actual_origin_null_fan_period_pairs Γ P A p fA hp hP hA s hs
  obtain ⟨m,hm⟩ := hPeriod.2 (a,b) ⟨ha,hb,hab,hAdj⟩
  let w := (fA ^ m) • t
  have hTri' : klein w ∈ actualOriginFramedFanTriangle A (a + (m : ℝ)) (b + (m : ℝ)) := by
    rw [←actual_origin_null_fan_triangle_zpow A (fA : SL(2, ℝ)) hA a b m]
    refine ⟨klein t,hTri,?_⟩
    rw [kleinAction_klein]
    rfl
  have hProj : OrbitSurface.projection Γ w = OrbitSurface.projection Γ z :=
    ((OrbitSurface.projection_eq_iff Γ t w).mpr ⟨fA ^ m,rfl⟩).symm.trans
      ((OrbitSurface.projection_eq_iff Γ z t).mpr ⟨g⁻¹,rfl⟩).symm
  exact ⟨j,s,a+(m : ℝ),b+(m : ℝ),w,hji,hs,hMajA,
    hm.1.1,hm.1.2.1,hm.1.2.2.1,hm.1.2.2.2,hm.2,hTri',hProj⟩

end WP.V5.Brownian.BC
