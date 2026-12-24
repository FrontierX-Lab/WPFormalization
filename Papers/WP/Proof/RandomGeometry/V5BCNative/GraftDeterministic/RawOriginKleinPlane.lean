import Papers.WP.Proof.RandomGeometry.V5BCNative.GraftDeterministic.RawHorocycle
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinTilePlane
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinSeamCorners

/-! The affine plane built from the actual original corner heights,
with the undecorated folded cusp having weight zero. -/
noncomputable section
open Set Metric
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Brownian.BC.GraftDeterministic
open Common VertexRoot StarPrefixCarrier RootForestGeometry DecorationPath
open CyclicReroot
open WP.V5.Brownian.BC.Geometry WP.V5.Local WP.V5.Local.Representation
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan

def graftKleinCorner (B : SL(2, ℝ)) (i : Fin 3) : ℂ :=
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (triangleKleinCorner i)

def graftOriginKleinWeight (g : GraftedData) (v : GraftVertex g) (B : SL(2, ℝ))
    (i : Fin 3) : ℝ := by
  classical
  exact if i = 2 ∧ graftLeaf g v then 0 else
    originKleinDecoration (B*triangleCornerSL i)⁻¹ / cubicOriginHeight (graftLambdas g v) i

def graftOriginKleinPlane (g : GraftedData) (v : GraftVertex g) (B : SL(2, ℝ)) : ℂ → ℝ :=
  kleinTrianglePlane (graftKleinCorner B 0) (graftKleinCorner B 1) (graftKleinCorner B 2)
    (graftOriginKleinWeight g v B 0) (graftOriginKleinWeight g v B 1)
    (graftOriginKleinWeight g v B 2)

theorem graftKleinCorner_eq_originPole (B : SL(2, ℝ)) (i : Fin 3) :
    originKleinPole (B*triangleCornerSL i)⁻¹ = graftKleinCorner B i := by
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  unfold graftKleinCorner
  rw [originKleinPole_eq_actual_ideal_point,inv_inv,←triangleCornerSL_klein_I]
  exact slKleinAction_mul_closed _ _ hI

theorem graftOriginKleinPlane_eval (g : GraftedData) (v : GraftVertex g) (B : SL(2, ℝ))
    (i : Fin 3) :
    graftOriginKleinPlane g v B (graftKleinCorner B i) = graftOriginKleinWeight g v B i := by
  have h := kleinTrianglePlane_eval (graftKleinCorner B 0) (graftKleinCorner B 1)
    (graftKleinCorner B 2) (graftOriginKleinWeight g v B 0) (graftOriginKleinWeight g v B 1)
    (graftOriginKleinWeight g v B 2) (finiteOriginKleinTile_nondegenerate B)
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem cubicOriginHeight_positive {L : LambdaTriple} (hL : ∀ i, 0 < L i) (i : Fin 3) :
    0 < cubicOriginHeight L i := by
  have h0 := hL 0
  have h1 := hL 1
  have h2 := hL 2
  fin_cases i <;> norm_num [cubicOriginHeight,horocycleData] <;> positivity

/-- At a decorated corner the support functional tests the actual corner
reciprocal height in the developed frame. -/
theorem graftOriginKleinCorner_plane_value (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (B : SL(2, ℝ))
    (i : Fin 3) (hi : i ≠ 2 ∨ ¬graftLeaf g v) (z : ℍ) (h : ℝ) :
    originKleinSupportPlane z h (graftKleinCorner B i) = graftOriginKleinWeight g v B i *
      (graftCornerInverseHeight g v i (B⁻¹ • z)/h) := by
  classical
  let M := (B*triangleCornerSL i)⁻¹
  let D := originKleinDecoration M
  let H := cubicOriginHeight (graftLambdas g v) i
  have hH : 0 < H := cubicOriginHeight_positive (graftLambdas_positive g hP hC v) i
  have hD : 0 < D := originKleinDecoration_pos M
  have hN : ¬(i = 2 ∧ graftLeaf g v) := by
    rintro ⟨h₁,h₂⟩
    exact hi.elim (fun h => h h₁) (fun h => h h₂)
  have hw : graftOriginKleinWeight g v B i = D/H := ite_eq_right hN
  have hInv := origin_horocycle_inverse_height_klein M z
  rw [show originKleinPole M = graftKleinCorner B i from graftKleinCorner_eq_originPole B i] at hInv
  have hEq : M • z = (cubicOriginFrame i)⁻¹ • (B⁻¹ • z) := by
    rw [show M = (triangleCornerSL i)⁻¹*B⁻¹ by simp [M,mul_inv_rev],mul_smul,
      ←mk_smul,QuotientGroup.mk_inv,triangleCornerSL_mk]
  rw [hw,originKleinSupportPlane,←(eq_div_iff hD.ne').mp hInv,graftCornerInverseHeight,
    ←hEq]
  change (1/(M • z).im * D)/h = D/H * (H/(M • z).im/h)
  field_simp [hH.ne']

/-- A point equidistant from a genuine cubic's original decorated
corners gives that tile's affine plane. -/
theorem graftOriginKleinPlane_eq_support (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (hv : ¬graftLeaf g v)
    (B : SL(2, ℝ)) (z : ℍ) (h : ℝ) (hh : 0 < h)
    (hHeight : ∀ i, graftCornerInverseHeight g v i (B⁻¹ • z) = h) :
    graftOriginKleinPlane g v B = originKleinSupportPlane z h := by
  have he (i : Fin 3) : originKleinSupportPlane z h (graftKleinCorner B i) =
      graftOriginKleinWeight g v B i := by
    rw [graftOriginKleinCorner_plane_value g hP hC v B i (Or.inr hv),hHeight,
      div_self hh.ne',mul_one]
  unfold graftOriginKleinPlane
  rw [←he 0,←he 1,←he 2]
  exact originKleinSupportPlane_eq_trianglePlane _ _ _ _ _ (finiteOriginKleinTile_nondegenerate B)

/-- Genuine shared decorated endpoint heights in any common developed
frame determine the same affine weight. -/
theorem graftOriginKleinWeight_eq_of_common (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v w : GraftVertex g) (B C : SL(2, ℝ))
    (i j : Fin 3) (hi : i ≠ 2 ∨ ¬graftLeaf g v) (hj : j ≠ 2 ∨ ¬graftLeaf g w)
    (z : ℍ) (hp : graftKleinCorner B i = graftKleinCorner C j)
    (hh : graftCornerInverseHeight g v i (B⁻¹ • z) =
      graftCornerInverseHeight g w j (C⁻¹ • z)) :
    graftOriginKleinWeight g v B i = graftOriginKleinWeight g w C j := by
  let h := graftCornerInverseHeight g w j (C⁻¹ • z)
  have hpos : 0 < h := div_pos
    (cubicOriginHeight_positive (graftLambdas_positive g hP hC w) j) (UpperHalfPlane.im_pos _)
  have hv := graftOriginKleinCorner_plane_value g hP hC v B i hi z h
  have hw := graftOriginKleinCorner_plane_value g hP hC w C j hj z h
  rw [hp,hh,show graftCornerInverseHeight g w j (C⁻¹ • z) = h from rfl,div_self hpos.ne',mul_one]
    at hv
  rw [show graftCornerInverseHeight g w j (C⁻¹ • z) = h from rfl,div_self hpos.ne',mul_one] at hw
  exact hv.symm.trans hw

theorem graftKleinCorner_eq_of_mk (B C : SL(2, ℝ))
    (h : (QuotientGroup.mk B : PSL2) = QuotientGroup.mk C) (i : Fin 3) :
    graftKleinCorner B i = graftKleinCorner C i :=
  slKleinAction_eq_of_mk_eq_closed B C h (by
    simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm i).le)

theorem graftOriginKleinWeight_eq_of_mk (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (B C : SL(2, ℝ))
    (h : (QuotientGroup.mk B : PSL2) = QuotientGroup.mk C) (i : Fin 3) :
    graftOriginKleinWeight g v B i = graftOriginKleinWeight g v C i := by
  classical
  by_cases hi : i = 2 ∧ graftLeaf g v
  · simp only [graftOriginKleinWeight,ite_eq_left hi]
  · have hDecorated : i ≠ 2 ∨ ¬graftLeaf g v := not_and_or.mp hi
    apply graftOriginKleinWeight_eq_of_common g hP hC v v B C i i hDecorated hDecorated
      UpperHalfPlane.I (graftKleinCorner_eq_of_mk B C h i)
    rw [←mk_smul,←mk_smul,QuotientGroup.mk_inv,QuotientGroup.mk_inv,h]

theorem graftOriginKleinPlane_eq_of_mk (g : GraftedData) (hP : ValidCode (patchCode g))
    (hC : ∀ p, ValidCode (g.children p)) (v : GraftVertex g) (B C : SL(2, ℝ))
    (h : (QuotientGroup.mk B : PSL2) = QuotientGroup.mk C) :
    graftOriginKleinPlane g v B = graftOriginKleinPlane g v C := by
  unfold graftOriginKleinPlane
  simp only [graftKleinCorner_eq_of_mk B C h,graftOriginKleinWeight_eq_of_mk g hP hC v B C h]

end WP.V5.Brownian.BC.GraftDeterministic
