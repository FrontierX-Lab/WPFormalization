import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginGenericSideRecognition
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginDualConnectivity

/-! On the specified original nondegenerate locus, the full intrinsic
roof has the exact cubic and width-one folded triangles. -/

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

/-- A physical cubic triangle is the full ideal contact set of its actual
positive original support plane. -/
def ActualOriginCubicTriangle (P : SL(2, ℝ)) (a b c : ℂ) : Prop :=
  let W := originKleinBoundaryWeight Γ P
  ∃ (w : ℍ) (h : ℝ), 0 < h ∧
    let X := originKleinSupportPlane w h
    (∀ q : ℂ, ‖q‖ = 1 → W q ≤ X q) ∧
    {q | ‖q‖ = 1 ∧ W q = X q} = ({a,b,c} : Set ℂ) ∧ 0 < orient a b c

/-- A physical folded triangle uses two consecutive contacts of its actual
width-one cusp and its actual null ideal pole. -/
def ActualOriginFoldedTriangle (P : SL(2, ℝ)) (a b c : ℂ) : Prop :=
  let W := originKleinBoundaryWeight Γ P
  ∃ (Q : SL(2, ℝ)) (f : Γ) (r x : ℝ),
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    let v := K Complex.I
    let E := actualOriginNullContactAbscissas Γ P Q r
    f ∈ primitiveParabolics Γ ∧
    (inFrame Q f = unipotent 1 ∨ inFrame Q f = -unipotent 1) ∧
    0 < r ∧ (∀ q : ℂ, ‖q‖ = 1 → W q ≤ r * (1 - (v * star q).re)) ∧
    x ∈ E ∧ x + 1 ∈ E ∧ a = K (finiteKleinIdeal x) ∧ b = K (finiteKleinIdeal (x + 1)) ∧ c = v

private theorem normalized_null_triangle_positive (Q : SL(2, ℝ)) (a b : ℝ) (hab : a < b) :
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q)
    0 < orient (K (finiteKleinIdeal a)) (K (finiteKleinIdeal b)) (K Complex.I) := by
  let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
  have hg : g.val.det = 1 := Q.det_coe
  have h := (kleinAction_orient_sign_closed g (finiteKleinIdeal a) (finiteKleinIdeal b)
    Complex.I (finiteKleinIdeal_norm a).le (finiteKleinIdeal_norm b).le (by simp)).1
  rw [hg,one_pow,one_mul] at h
  apply h.mpr
  rw [orient_finiteIdeal_pair_infty]
  exact div_pos (mul_pos (by norm_num) (sub_pos.mpr hab)) (by positivity)

set_option maxHeartbeats 2100000 in
-- The selected roof triangle either already has all three positive contacts or lies in a true null fan.
/-- At every finite actual point in the original nondegenerate locus the
intrinsic roof is covered by a genuine cubic or width-one folded triangle. -/
theorem actual_cofinite_origin_cubic_or_folded_triangle_cover
    (hf : OrbitSurface.area Γ univ ≠ ⊤) (P : SL(2, ℝ)) (p : Γ)
    (hp : p ∈ primitiveParabolics Γ)
    (hP : inFrame P p = unipotent 1 ∨ inFrame P p = -unipotent 1)
    (hCubic : ActualOriginCubicContacts Γ P) (hSingle : ActualOriginSingleNullOrbit Γ P)
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ a b c : ℂ, (ActualOriginCubicTriangle Γ P a b c ∨ ActualOriginFoldedTriangle Γ P a b c) ∧
      q ∈ convexHull ℝ ({a,b,c} : Set ℂ) := by
  let W := originKleinBoundaryWeight Γ P
  obtain ⟨x,y,z,a,b,c,hX,ha,hb,hc,hABC,hTri,hRoof⟩ :=
    actual_cofinite_origin_roof_triangle_cover Γ hf P p hp hP q hq
  let X (u : ℂ) := x + y * u.re + z * u.im
  let C := {u | ‖u‖ = 1 ∧ W u = X u}
  let L : ℂ := ⟨y,z⟩
  have hAff (u : ℂ) : X u = x + (L * star u).re := by
    simp only [X,L,Complex.star_def,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  have hMaj (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ x + (L * star u).re :=
    (hX u hu).trans_eq (hAff u)
  have hxB : ‖L‖ ≤ x := klein_affine_slope_le_of_nonnegative_boundary x L
    (fun u hu => (originKleinBoundaryWeight_nonneg Γ P u).trans (hMaj u hu))
  have hx : 0 < x := by
    apply lt_of_le_of_ne ((norm_nonneg _).trans hxB)
    intro h
    have hL : L = 0 := norm_eq_zero.mp (le_antisymm (h ▸ hxB) (norm_nonneg _))
    have hZero (u : ℂ) : X u = 0 := by rw [hAff,hL,←h,zero_mul,Complex.zero_re,zero_add]
    let u := originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ)))
    have hW : 0 < W u := by
      change 0 < originKleinBoundaryWeight Γ P
        (originKleinPole (P⁻¹ * ((1⁻¹ : Γ) : SL(2, ℝ))))
      rw [originKleinBoundaryWeight_at_site Γ P p hp hP (1 : Γ)]
      exact originKleinDecoration_pos _
    exact hW.not_ge ((hX u (originKleinPole_norm _)).trans_eq (hZero u))
  have hE : (fun u => x + (L * star u).re) = X := funext fun u => (hAff u).symm
  rcases actual_origin_affine_majorant_finite_or_other_cusp Γ hf P p hp hP x L hx hMaj with
    ⟨w,h,hh,hP'⟩ | ⟨g,Q,d,hg,hd,hQ,hV,hP'⟩
  · have hPlane : X = originKleinSupportPlane w h := hE.symm.trans hP'
    have hSupp (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ originKleinSupportPlane w h u :=
      (hX u hu).trans_eq (congrFun hPlane u)
    have hC : {u | ‖u‖ = 1 ∧ W u = originKleinSupportPlane w h u} = ({a,b,c} : Set ℂ) := by
      have h := hCubic w h hh hSupp a b c
        ⟨ha.1,ha.2.trans (congrFun hPlane a)⟩
        ⟨hb.1,hb.2.trans (congrFun hPlane b)⟩
        ⟨hc.1,hc.2.trans (congrFun hPlane c)⟩ hABC
      exact h
    exact ⟨a,b,c,Or.inl ⟨w,h,hh,hSupp,hC,hABC⟩,hTri⟩
  · obtain ⟨f,Q',hf',hQ',hPole⟩ := actual_origin_parabolic_unit_frame_same_pole Γ g hg Q d hd hQ
    let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
    let v := K Complex.I
    have hNull : X = fun u => x * (1 - (v * star u).re) := by
      change X = fun u => x * (1 - (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ Q')
        Complex.I * star u).re)
      rw [hPole]
      exact hE.symm.trans hP'
    have hNullSupp (u : ℂ) (hu : ‖u‖ = 1) : W u ≤ x * (1 - (v * star u).re) :=
      (hX u hu).trans_eq (congrFun hNull u)
    have hHull : q ∈ convexHull ℝ C := (convexHull_mono (show ({a,b,c} : Set ℂ) ⊆ C from by
      rintro u (rfl | rfl | rfl)
      · exact ha
      · exact hb
      · exact hc)) hTri
    have hNullHull : q ∈ convexHull ℝ {u | ‖u‖ = 1 ∧ W u = x * (1 - (v * star u).re)} := by
      change q ∈ convexHull ℝ {u | ‖u‖ = 1 ∧ W u = X u} at hHull
      rwa [hNull] at hHull
    obtain ⟨t,ht,ht',_,hTri'⟩ :=
      actual_origin_null_hull_width_one_fold_of_single_orbit Γ P Q' p f hp hP hQ' x hx q hq
        (hSingle Q' f x hf' hQ' hx hNullSupp) hNullHull
    exact ⟨K (finiteKleinIdeal t),K (finiteKleinIdeal (t+1)),v,
      Or.inr ⟨Q',f,x,t,hf',hQ',hx,hNullSupp,ht,ht',rfl,rfl,rfl⟩,hTri'⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
/-- The specifically selected triangles have distinct ideal corners in
physical counterclockwise order. -/
theorem actual_origin_cubic_or_folded_triangle_oriented (P : SL(2, ℝ)) (a b c : ℂ)
    (h : ActualOriginCubicTriangle Γ P a b c ∨ ActualOriginFoldedTriangle Γ P a b c) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ ‖c‖ = 1 ∧ 0 < orient a b c := by
  rcases h with h | h
  · obtain ⟨w,k,hk,hMaj,hD,hOri⟩ := h
    let D := {q | ‖q‖ = 1 ∧ originKleinBoundaryWeight Γ P q = originKleinSupportPlane w k q}
    have hE : D = ({a,b,c} : Set ℂ) := hD
    exact ⟨(show a ∈ D by rw [hE]; simp).1,
      (show b ∈ D by rw [hE]; simp).1,(show c ∈ D by rw [hE]; simp).1,hOri⟩
  · obtain ⟨Q,f,r,x,hf,hQ,hr,hMaj,hx,hx',rfl,rfl,rfl⟩ := h
    let g := Matrix.SpecialLinearGroup.mapGL ℝ Q
    exact ⟨(kleinAction_norm_one_iff g (finiteKleinIdeal_norm x).le).mpr (finiteKleinIdeal_norm x),
      (kleinAction_norm_one_iff g (finiteKleinIdeal_norm (x+1)).le).mpr
        (finiteKleinIdeal_norm (x+1)),
      (kleinAction_norm_one_iff g (by simp : ‖Complex.I‖ ≤ 1)).mpr (by simp),
      normalized_null_triangle_positive Q x (x+1) (lt_add_one x)⟩

end WP.V5.Brownian.BC
