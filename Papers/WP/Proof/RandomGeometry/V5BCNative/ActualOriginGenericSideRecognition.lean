import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginNullSidePair

/-! Under the original two nondegeneracy conditions, the other face at each
positive-site side has exactly its geometric cubic or width-one folded type. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Every nondegenerate positive face has exactly its three original contact poles. -/
def ActualOriginCubicContacts (P : SL(2, ℝ)) : Prop :=
  let W := originKleinBoundaryWeight Γ P
  ∀ (w : ℍ) (k : ℝ), 0 < k →
    let Y := originKleinSupportPlane w k
    let D := {u | ‖u‖ = 1 ∧ W u = Y u}
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ Y u) →
    ∀ a b c : ℂ, a ∈ D → b ∈ D → c ∈ D → 0 < orient a b c → D = {a,b,c}

/-- Positive contacts of each actual null support are one orbit under its
original primitive width-one period, when contacts exist. -/
def ActualOriginSingleNullOrbit (P : SL(2, ℝ)) : Prop :=
  let W := originKleinBoundaryWeight Γ P
  ∀ (Q : SL(2, ℝ)) (f : Γ) (r : ℝ), f ∈ primitiveParabolics Γ →
    (inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) → 0 < r →
    let v := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q) Complex.I
    let E := actualOriginNullContactAbscissas Γ P Q r
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ r * (1 - (v * star u).re)) →
    ∀ a ∈ E, ∀ b ∈ E, ∃ n : ℤ, b = a + (n : ℝ)

set_option maxHeartbeats 2500000 in
-- The adjacent affine support is classified in the same physical cusp frame and decoration.
/-- On the locus with exactly three contacts at each positive triangular
face and one positive period orbit at each null face, a positive-site side
is paired to exactly the original cubic or folded triangular face across it. -/
theorem actual_origin_generic_opposite_face_cubic_or_folded
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (a b : ℂ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) (x y z : ℝ) :
    let W := originKleinBoundaryWeight Γ P
    let X (u : ℂ) := x + y * u.re + z * u.im
    let C := {u | ‖u‖ = 1 ∧ W u = X u}
    let J := orient a b
    ActualOriginCubicContacts Γ P → ActualOriginSingleNullOrbit Γ P →
    (∀ u : ℂ, ‖u‖ = 1 → W u ≤ X u) →
    0 < W a → W a = X a → 0 < W b → W b = X b →
    (∀ u : ℂ, ‖u‖ = 1 → J u < 0 → W u < X u) →
    ∃ (d e f : ℝ) (c : ℂ),
      let Y (u : ℂ) := d + e * u.re + f * u.im
      let D := {u | ‖u‖ = 1 ∧ W u = Y u}
      (∀ u : ℂ, ‖u‖ = 1 → W u ≤ Y u) ∧
      a ∈ D ∧ b ∈ D ∧ c ∈ D ∧ 0 < orient b a c ∧
      convexHull ℝ C ∩ convexHull ℝ D = segment ℝ a b ∧
      ((∃ (w : ℍ) (k : ℝ), 0 < k ∧ Y = originKleinSupportPlane w k ∧ D = {b,a,c}) ∨
       ∃ (g : Γ) (Q : SL(2, ℝ)) (s : ℝ),
         let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
         let E := actualOriginNullContactAbscissas Γ P Q d
         g ∈ primitiveParabolics Γ ∧
         (inFrame Q g = unipotent 1 ∨ inFrame Q g = -unipotent 1) ∧
         Y = (fun u => d * (1 - (c * star u).re)) ∧
         c = K Complex.I ∧ s ∈ E ∧ s + 1 ∈ E ∧
         b = K (finiteKleinIdeal s) ∧ a = K (finiteKleinIdeal (s + 1)) ∧
         kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) b = a ∧
         kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (g : SL(2, ℝ))) c = c) := by
  intro W X C J hCubic hSingle hX haP hA hbP hB hStrict
  obtain ⟨d,e,f,c,hY,hc,hSign,hSide,hInter,_⟩ :=
    actual_origin_physical_positive_site_side_paired Γ P p hp hP a b ha hb hab
      x y z hX haP hA hbP hB hStrict
  let Y (u : ℂ) := d + e * u.re + f * u.im
  let D := {u | ‖u‖ = 1 ∧ W u = Y u}
  have hEndpoint (u : ℂ) (hu : u ∈ C) (hU : u ∈ segment ℝ a b) : u ∈ D := by
    have hU' : u ∈ convexHull ℝ C ∩ convexHull ℝ D := hInter.symm ▸ hU
    have hR₁ := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W x y z hX u hU'.1
    have hR₂ := actual_origin_boundary_majorant_eq_envelope_on_contact_hull W d e f hY u hU'.2
    exact ⟨hu.1,hu.2.trans (hR₁.trans hR₂.symm)⟩
  have haD : a ∈ D := hEndpoint a ⟨ha,hA⟩ (left_mem_segment _ _ _)
  have hbD : b ∈ D := hEndpoint b ⟨hb,hB⟩ (right_mem_segment _ _ _)
  let L : ℂ := ⟨e,f⟩
  have hForm (u : ℂ) : Y u = d + (L * star u).re := by
    simp only [Y,L,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ d + (L * star u).re :=
    (hY u hu).trans_eq (hForm u)
  have hNorm : ‖L‖ ≤ d := klein_affine_slope_le_of_nonnegative_boundary d L
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans (hMaj u hu))
  have hd : 0 < d := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hNorm)
    intro h
    have hL : L = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hNorm) (norm_nonneg _))
    have hYa : Y a = 0 := by rw [hForm,hL,←h,zero_mul,Complex.zero_re,zero_add]
    exact haP.ne' (haD.2.trans hYa)
  have hEq : (fun u => d + (L * star u).re) = Y := funext fun u => (hForm u).symm
  have hBAC : 0 < orient b a c := by
    rw [orient_reverse]
    exact neg_pos.mpr hSign
  rcases actual_origin_affine_majorant_finite_or_other_cusp Γ hf P p hp hP d L hd hMaj with
    ⟨w,k,hk,hK⟩ | ⟨g,Q,s,hg,hs,hQ,hV,hNull⟩
  · have hYK : Y = originKleinSupportPlane w k := hEq.symm.trans hK
    have hYKMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ originKleinSupportPlane w k u :=
      (hY u hu).trans_eq (congrFun hYK u)
    have hD : D = {b,a,c} := by
      have h := hCubic w k hk hYKMaj b a c
        ⟨hbD.1,hbD.2.trans (congrFun hYK b)⟩
        ⟨haD.1,haD.2.trans (congrFun hYK a)⟩
        ⟨hc.1,hc.2.trans (congrFun hYK c)⟩ hBAC
      rw [←hYK] at h
      exact h
    exact ⟨d,e,f,c,hY,haD,hbD,hc,hBAC,hInter,Or.inl ⟨w,k,hk,hYK,hD⟩⟩
  · obtain ⟨g',Q',hg',hQ',hPole⟩ :=
      actual_origin_parabolic_unit_frame_same_pole Γ g hg Q s hs hQ
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
    let v := K Complex.I
    have hYNull : Y = fun u => d * (1 - (v * star u).re) := by
      have h := hEq.symm.trans hNull
      change Y = fun u => d * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
        Complex.I * star u).re) at h
      change Y = fun u => d * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
        Complex.I * star u).re)
      rw [hPole]
      exact h
    have hYMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ d * (1 - (v * star u).re) :=
      (hY u hu).trans_eq (congrFun hYNull u)
    have hVu : ‖v‖ = 1 :=
      (kleinAction_norm_one_iff _ (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp)
    have hVzero : W v = 0 := by
      change W (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q') Complex.I) = 0
      rwa [hPole]
    have hSelf : (v * star v).re = 1 := by
      rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq,hVu,one_pow]
    have hYv : Y v = 0 := by
      rw [hYNull]
      change d * (1 - (v * star v).re) = 0
      rw [hSelf,sub_self,mul_zero]
    have hHalf (u : ℂ) (hu : ‖u‖ = 1) (he : W u = d * (1 - (v * star u).re)) :
        0 ≤ orient b a u := by
      rw [orient_reverse]
      exact neg_nonneg.mpr (hSide u ⟨hu,he.trans (congrFun hYNull u).symm⟩)
    obtain ⟨t,ht,ht',hbK,haK,hOri,hMove,hFix⟩ :=
      actual_origin_null_base_side_exact_width_one Γ P Q' p g' hp hP hQ' d b a hb ha hab.symm
        hYMaj hbP (hbD.2.trans (congrFun hYNull b)) haP (haD.2.trans (congrFun hYNull a))
        hHalf (hSingle Q' g' d hg' hQ' hd hYMaj)
    exact ⟨d,e,f,v,hY,haD,hbD,⟨hVu,hVzero.trans hYv.symm⟩,hOri,hInter,
      Or.inr ⟨g',Q',t,hg',hQ',hYNull,rfl,ht,ht',hbK,haK,hMove,hFix⟩⟩

end WP.V5.Brownian.BC
