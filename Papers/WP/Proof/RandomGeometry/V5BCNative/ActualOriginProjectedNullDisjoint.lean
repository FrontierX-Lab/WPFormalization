import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginProjectedFaceDisjoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginLabelledNullOrbits

/-! Null triangle collision detection in the actual deck quotient.
An interior collision recognizes the retained cusp label. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Stage1.RegularizedHeat

namespace WP.V5.Brownian.BC

/-- The genuine null fan cell above the given pair of contact abscissas. -/
def actualOriginNullTriangleInterior (Q : SL(2, ℝ)) (a b : ℝ) : Set ℍ :=
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
  {z | klein z ∈ interior (convexHull ℝ
    ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ))}

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

set_option maxHeartbeats 2500000 in
-- The transported support and the target support have a common interior point.
/-- If null cell interiors meet after projection, the same deck map
transporting the lift of the point also transports the original cusp pole. -/
theorem actual_origin_null_projected_interiors_collision_transports_pole
    (P Q Q' : SL(2, ℝ)) (p g : Γ) (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (r r' a b a' b' : ℝ) (hr : 0 < r)
    (ha : a ∈ actualOriginNullContactAbscissas Γ P Q r)
    (hb : b ∈ actualOriginNullContactAbscissas Γ P Q r)
    (ha' : a' ∈ actualOriginNullContactAbscissas Γ P Q' r')
    (hb' : b' ∈ actualOriginNullContactAbscissas Γ P Q' r') :
    let W := originKleinBoundaryWeight Γ P
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (K Complex.I * star u).re)) →
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r' * (1 - (K' Complex.I * star u).re)) →
    ∀ z ∈ actualOriginNullTriangleInterior Q a b,
      g • z ∈ actualOriginNullTriangleInterior Q' a' b' →
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) (K Complex.I) =
        K' Complex.I := by
  intro W K K' hMaj hMaj' z hz hgz
  let G := (g : SL(2, ℝ))
  let B := G * Q
  let U := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
  let v := U Complex.I
  let v' := K' Complex.I
  let s := r * originKleinDecoration Q⁻¹ / originKleinDecoration B⁻¹
  let T : Set ℂ := {K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I}
  let T' : Set ℂ := {U (finiteKleinIdeal a),U (finiteKleinIdeal b),v}
  let C := {u : ℂ | ‖u‖ = 1 ∧ W u = s * (1 - (v * star u).re)}
  let D := {u : ℂ | ‖u‖ = 1 ∧ W u = r' * (1 - (v' * star u).re)}
  obtain ⟨hs,hY,hFans⟩ := actual_origin_null_fan_deck_transport Γ P Q p g hp hP r hr hMaj
  have hSub : convexHull ℝ T' ⊆ convexHull ℝ C :=
    actual_origin_null_contact_triangle_subset Γ P B p hp hP s a b
      (hFans.symm ▸ ha) (hFans.symm ▸ hb) hY
  have hSub' : convexHull ℝ
      ({K' (finiteKleinIdeal a'),K' (finiteKleinIdeal b'),v'} : Set ℂ) ⊆ convexHull ℝ D :=
    actual_origin_null_contact_triangle_subset Γ P Q' p hp hP r' a' b' ha' hb' hMaj'
  have hComp (u : ℂ) (hu : ‖u‖ ≤ 1) :
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) (K u) = U u :=
    (slKleinAction_mul_closed _ _ (by simpa using hu)).symm
  have hTN : T ⊆ closedBall (0 : ℂ) 1 := by
    rintro _ (rfl | rfl | rfl)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm a).le)
    · exact kleinAction_maps_closedDisk _ (by simpa using (finiteKleinIdeal_norm b).le)
    · exact kleinAction_maps_closedDisk _ (by simp)
  have hT : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) '' T = T' := by
    change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ G) ''
      ({K (finiteKleinIdeal a),K (finiteKleinIdeal b),K Complex.I} : Set ℂ) = _
    rw [Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,
      hComp _ (finiteKleinIdeal_norm a).le,hComp _ (finiteKleinIdeal_norm b).le,hComp _ (by simp)]
  have hz' : klein (g • z) ∈ convexHull ℝ C := by
    apply hSub
    rw [←hT,←kleinAction_image_convexHull_closed_exact _ _ hTN]
    refine ⟨klein z,interior_subset hz,?_⟩
    rw [kleinAction_klein]
    rfl
  have hgz' : klein (g • z) ∈ interior (convexHull ℝ D) := interior_mono hSub' hgz
  let X (u : ℂ) := s + (-s*v.re)*u.re + (-s*v.im)*u.im
  let Y (u : ℂ) := r' + (-r'*v'.re)*u.re + (-r'*v'.im)*u.im
  have hXform (u : ℂ) : X u = s * (1 - (v * star u).re) := by
    simp only [X,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hYform (u : ℂ) : Y u = r' * (1 - (v' * star u).re) := by
    simp only [Y,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hMajX (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ X u := (hY u hu).trans_eq (hXform u).symm
  have hMajY (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ Y u := (hMaj' u hu).trans_eq (hYform u).symm
  have hPlane : Y = X := by
    by_contra h
    have hDis := actual_origin_distinct_support_face_interior_disjoint W r' (-r'*v'.re) (-r'*v'.im)
      s (-s*v.re) (-s*v.im) hMajY hMajX h
    change Disjoint (interior (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = Y u}))
      (convexHull ℝ {u : ℂ | ‖u‖ = 1 ∧ W u = X u}) at hDis
    simp_rw [hXform,hYform] at hDis
    exact Set.disjoint_left.mp hDis hgz' hz'
  have hv : ‖v‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hv' : ‖v'‖ = 1 :=
    (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
  have hSelf : (v' * star v').re = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hv',one_pow]
  have he := congrFun hPlane v'
  rw [hXform,hYform,hSelf,sub_self,mul_zero] at he
  have hvv' := actual_null_ideal_eq_of_zero v v' hv hv'
    ((mul_eq_zero.mp he.symm).resolve_left hs.ne')
  exact (hComp Complex.I (by simp)).trans hvv'.symm

/-- The null fan sectors of two distinct original retained labels have
no overlapping projected interiors in the very same quotient. -/
theorem actual_origin_projected_null_triangle_interiors_disjoint_of_distinct_labels
    {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i j k : Fin n) (hjk : j ≠ k)
    (r r' a b a' b' : ℝ) (hr : 0 < r) :
    let Γ := S.lift.group
    let P := S.atlas.scaling (S.labels i)
    let Q := S.atlas.scaling (S.labels j)
    let Q' := S.atlas.scaling (S.labels k)
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let K' := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
    let W := originKleinBoundaryWeight Γ P
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (K Complex.I * star u).re)) →
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r' * (1 - (K' Complex.I * star u).re)) →
    a ∈ actualOriginNullContactAbscissas Γ P Q r →
    b ∈ actualOriginNullContactAbscissas Γ P Q r →
    a' ∈ actualOriginNullContactAbscissas Γ P Q' r' →
    b' ∈ actualOriginNullContactAbscissas Γ P Q' r' →
    Disjoint (OrbitSurface.projection Γ '' actualOriginNullTriangleInterior Q a b)
      (OrbitSurface.projection Γ '' actualOriginNullTriangleInterior Q' a' b') := by
  intro Γ P Q Q' K K' W hMaj hMaj' ha hb ha' hb'
  let _ : DiscreteTopology Γ := S.discrete
  let _ : IsCancelSMul Γ ℍ := S.free
  let p := S.atlas.generator (S.labels i)
  let q := S.atlas.generator (S.labels j)
  let q' := S.atlas.generator (S.labels k)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  have hQ' := atlas_generator_signed_frame Γ S.atlas (S.labels k)
  have hq := atlas_generator_primitive Γ S.atlas (S.labels j)
  have hq' := atlas_generator_primitive Γ S.atlas (S.labels k)
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,hz,rfl⟩ ⟨z',hz',he⟩
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp he.symm
  have hgz : g • z ∈ actualOriginNullTriangleInterior Q' a' b' := hMove ▸ hz'
  have hPole := actual_origin_null_projected_interiors_collision_transports_pole Γ P Q Q' p g
    hp hP r r' a b a' b' hr ha hb ha' hb' hMaj hMaj' z hz hgz
  have hClass := (primitive_cuspClass_eq_iff_pole_orbit Γ q q' hq hq' Q Q' 1 1
    one_ne_zero one_ne_zero hQ hQ').mpr ⟨g,hPole⟩
  have hLabel : S.labels j = S.labels k := CuspAtlasCount.cuspClass_injective Γ S.atlas hClass
  exact hjk (S.labels.injective hLabel)

private theorem actual_origin_null_triangle_strip_of_mem (Q : SL(2, ℝ)) (a b : ℝ)
    (hab : a < b) (z : ℍ) (hz : z ∈ actualOriginNullTriangleInterior Q a b) :
    a < (Q⁻¹ • z).re ∧ (Q⁻¹ • z).re < b := by
  have hT : actualOriginNullTriangleInterior Q a b =
      (fun q : ℍ => Q • q) '' semiIdealTriangle ((a+b)/2) ((b-a)/2) 0 Real.pi :=
    actual_origin_moebius_ideal_triangle_interior Q a b hab
  rw [hT] at hz
  obtain ⟨u,hu,rfl⟩ := hz
  rw [inv_smul_smul]
  simp only [semiIdealTriangle,mem_ofPred_eq,Real.cos_zero,Real.cos_pi,mul_neg,mul_one] at hu
  exact ⟨by linarith only [hu.1], by linarith only [hu.2.1]⟩

/-- Separate actual sectors of one retained cusp by their canonical
half-open period. A projected interior collision forces both original
consecutive endpoint abscissas to be equal. -/
theorem actual_origin_projected_null_period_collision_same_pair
    (P Q : SL(2, ℝ)) (p f : Γ)
    (hp : p ∈ primitiveParabolics Γ) (hf : f ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hQ : inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1)
    (r a b a' b' : ℝ) (hr : 0 < r) (hab : a < b) (hab' : a' < b')
    (haStart : a ∈ Ico (0 : ℝ) 1) (ha'Start : a' ∈ Ico (0 : ℝ) 1) :
    let E := actualOriginNullContactAbscissas Γ P Q r
    let W := originKleinBoundaryWeight Γ P
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    a ∈ E → b ∈ E → a' ∈ E → b' ∈ E →
    (∀ t ∈ E, ¬ (a < t ∧ t < b)) → (∀ t ∈ E, ¬ (a' < t ∧ t < b')) →
    ∀ z ∈ actualOriginNullTriangleInterior Q a b,
      ∀ z' ∈ actualOriginNullTriangleInterior Q a' b',
        OrbitSurface.projection Γ z = OrbitSurface.projection Γ z' → (a,b) = (a',b') := by
  intro E W v hMaj ha hb ha' hb' hAdj hAdj' z hz z' hz' he
  obtain ⟨g,hMove⟩ := (OrbitSurface.projection_eq_iff Γ z z').mp he
  have hgz : g • z ∈ actualOriginNullTriangleInterior Q a' b' := hMove ▸ hz'
  have hPole := actual_origin_null_projected_interiors_collision_transports_pole Γ P Q Q p g hp hP
    r r a b a' b' hr ha hb ha' hb' hMaj hMaj z hz hgz
  obtain ⟨m,hm⟩ := cusp_boundary_fix_is_power Γ f hf Q 1 one_ne_zero hQ g hPole
  have hStrip := actual_origin_null_triangle_strip_of_mem Q a b hab z hz
  have hStrip' := actual_origin_null_triangle_strip_of_mem Q a' b' hab' z' hz'
  have hShift := framed_parabolic_zpow Q f 1 hQ m (Q⁻¹ • z)
  rw [mul_one,smul_inv_smul] at hShift
  have hZ : (Q⁻¹ • z').re = (m : ℝ) + (Q⁻¹ • z).re := by
    have h := hMove
    rw [hm] at h
    change (((f ^ m : Γ) : SL(2, ℝ)) • z) = z' at h
    rw [Subgroup.coe_zpow,hShift] at h
    have he := congrArg (fun q : ℍ => (Q⁻¹ • q).re) h
    rw [inv_smul_smul,UpperHalfPlane.vadd_re] at he
    exact he.symm
  have hStart : a + (m : ℝ) = a' := by
    rcases lt_trichotomy (a + (m : ℝ)) a' with h | h | h
    · have hE : a' + ((-m : ℤ) : ℝ) ∈ E :=
        actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a' ha' (-m)
      rw [Int.cast_neg] at hE
      exact (hAdj _ hE ⟨by linarith only [h],by linarith only [hZ,hStrip.2,hStrip'.1]⟩).elim
    · exact h
    · have hE : a + (m : ℝ) ∈ E :=
        actual_origin_null_contact_abscissas_periodic Γ P Q p f hp hP hQ r a ha m
      exact (hAdj' _ hE ⟨h,by linarith only [hZ,hStrip.1,hStrip'.2]⟩).elim
  have hmL : (-1 : ℝ) < (m : ℝ) := by linarith only [hStart,haStart.2,ha'Start.1]
  have hmH : (m : ℝ) < 1 := by linarith only [hStart,haStart.1,ha'Start.2]
  have hmL' : (-1 : ℤ) < m := by exact_mod_cast hmL
  have hmH' : m < (1 : ℤ) := by exact_mod_cast hmH
  have hm0 : m = 0 := by omega
  have haEq : a = a' := by simpa only [hm0,Int.cast_zero,add_zero] using hStart
  refine Prod.ext haEq ?_
  rcases lt_trichotomy b b' with h | h | h
  · exact (hAdj' b hb ⟨haEq ▸ hab,h⟩).elim
  · exact h
  · exact (hAdj b' hb' ⟨haEq.symm ▸ hab',h⟩).elim

end WP.V5.Brownian.BC
