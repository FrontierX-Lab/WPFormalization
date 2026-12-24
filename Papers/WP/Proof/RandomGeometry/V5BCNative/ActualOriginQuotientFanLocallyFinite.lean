import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginQuotientFanPartition
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginIdealHullCompactCut

/-! The universal lift of the actual quotient fan is locally finite.  Every
corner belongs to a genuine marked cusp orbit, whose translated physical
heights are uniformly bounded on each fixed compact set upstairs. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Stage1.CuspFourier
open WP.V5.Local.BorderedWP.TraceCoordinates

namespace WP.V5.Brownian.BC

variable {Δ : SurfaceGroup} {n : ℕ} (S : LabelledCuspGeometry Δ n) (i : Fin n)

local notation "Γ" => S.lift.group
local notation "P" => S.atlas.scaling (S.labels i)

/-- The three genuine physical ideal corners of a quotient fan triangle, in cyclic order. -/
def actualOriginQuotientFanVertex (t : ActualOriginQuotientFanCell S i) : Fin 3 → ℂ :=
  let K := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (actualOriginQuotientFanFrame S i t))
  let ab := actualOriginQuotientFanPair S i t
  ![K (finiteKleinIdeal ab.1), K (finiteKleinIdeal ab.2), K Complex.I]

/-- The closed physical triangle is the true hull of its three indexed ideal vertices. -/
theorem actual_origin_quotient_fan_triangle_eq_hull (t : ActualOriginQuotientFanCell S i) :
    actualOriginFramedFanTriangle (actualOriginQuotientFanFrame S i t)
        (actualOriginQuotientFanPair S i t).1 (actualOriginQuotientFanPair S i t).2 =
      convexHull ℝ (range (actualOriginQuotientFanVertex S i t)) := by
  apply congrArg (convexHull ℝ)
  ext u
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem positive_weight_is_origin_site (u : ℂ) (hu : 0 < originKleinBoundaryWeight Γ P u) :
    ∃ g : Γ, u = originKleinPole (P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ))) := by
  by_contra! h
  have he := originKleinBoundaryWeight_off_sites Γ P u (fun g e => h g e.symm)
  exact hu.ne' he

/-- Every ideal vertex of each actual fan triangle belongs to a true marked
parabolic orbit, including the retained null apex. -/
theorem actual_origin_quotient_fan_vertex_is_labelled (t : ActualOriginQuotientFanCell S i)
    (k : Fin 3) :
    ∃ (j : Fin n) (g : Γ), actualOriginQuotientFanVertex S i t k =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        ((g : SL(2, ℝ)) * S.atlas.scaling (S.labels j))) Complex.I := by
  have hSite (u : ℂ) (hu : ∃ g : Γ, u = originKleinPole (P⁻¹ * ((g⁻¹ : Γ) : SL(2, ℝ)))) :
      ∃ (j : Fin n) (g : Γ), u = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ
        ((g : SL(2, ℝ)) * S.atlas.scaling (S.labels j))) Complex.I := by
    obtain ⟨g,rfl⟩ := hu
    exact ⟨i,g,by rw [originKleinPole_eq_actual_ideal_point,mul_inv_rev,Subgroup.coe_inv,inv_inv,
      inv_inv]⟩
  let _ := S.discrete
  let _ := S.free
  let p := S.atlas.generator (S.labels i)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels i)
  have hP := atlas_generator_signed_frame Γ S.atlas (S.labels i)
  rcases t with t | t
  · apply hSite
    have he := t.2.property.2
    fin_cases k
    · obtain ⟨g,he,_⟩ := he.1
      exact ⟨g,he⟩
    · obtain ⟨g,he,_⟩ := he.2.1
      exact ⟨g,he⟩
    · obtain ⟨g,he,_⟩ := he.2.2
      exact ⟨g,he⟩
  · let j := t.1
    let Q := S.atlas.scaling (S.labels j)
    let r := actualOriginRetainedSupportCoefficient S i j
    let u := t.2.val
    have hAdj := t.2.property.1
    fin_cases k
    · exact hSite _ (positive_weight_is_origin_site S i _
        (actual_origin_null_fan_site_contact Γ P Q p hp hP r u.1 hAdj.1).2.2)
    · exact hSite _ (positive_weight_is_origin_site S i _
        (actual_origin_null_fan_site_contact Γ P Q p hp hP r u.2 hAdj.2.1).2.2)
    · exact ⟨j,1,by rw [Subgroup.coe_one,one_mul]; rfl⟩

private theorem actual_labelled_height_uniform_on_compact (j : Fin n)
    (K : Set ℍ) (hK : IsCompact K) :
    ∃ H : ℝ, 0 < H ∧ ∀ z ∈ K, ∀ g : Γ,
      ((S.atlas.scaling (S.labels j))⁻¹ • (g • z)).im ≤ H := by
  let _ := S.discrete
  let _ := S.free
  let Q := S.atlas.scaling (S.labels j)
  let p := S.atlas.generator (S.labels j)
  have hp := atlas_generator_primitive Γ S.atlas (S.labels j)
  have hQ := atlas_generator_signed_frame Γ S.atlas (S.labels j)
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall UpperHalfPlane.I
  let o := Q⁻¹ • UpperHalfPlane.I
  obtain ⟨f,hf⟩ := actual_origin_height_maximum_attained Γ Q p hp hQ o
  let M := (inFrame Q (f : SL(2, ℝ)) • o).im
  refine ⟨Real.exp (R + Real.log M),Real.exp_pos _,fun z hz g => ?_⟩
  let F := (g : SL(2, ℝ))
  have h₀ : (Q⁻¹ • (F • UpperHalfPlane.I)).im ≤ M := by
    simpa only [F,M,o,inFrame,mul_smul,smul_inv_smul] using hf g
  have hd := UpperHalfPlane.dist_log_im_le (Q⁻¹ • (F • z)) (Q⁻¹ • (F • UpperHalfPlane.I))
  rw [(isometry_smul ℍ Q⁻¹).dist_eq,(isometry_smul ℍ F).dist_eq,Real.dist_eq] at hd
  have hLog := Real.log_le_log (Q⁻¹ • (F • UpperHalfPlane.I)).im_pos h₀
  have hAbs := (le_abs_self (Real.log (Q⁻¹ • (F • z)).im -
    Real.log (Q⁻¹ • (F • UpperHalfPlane.I)).im)).trans hd
  have hzR : dist z UpperHalfPlane.I ≤ R := mem_closedBall.mp (hR hz)
  change (Q⁻¹ • (F • z)).im ≤ _
  rw [←Real.exp_log (Q⁻¹ • (F • z)).im_pos]
  apply Real.exp_le_exp.mpr
  linarith only [hLog,hAbs,hzR]

/-- In the actual deck lift, a compact upper-half-plane set meets only
finitely many translates of any one indexed physical quotient triangle. -/
theorem actual_origin_quotient_fan_compact_meets_finitely_many_translates
    (t : ActualOriginQuotientFanCell S i) (K : Set ℍ) (hK : IsCompact K) :
    let T := {z : ℍ | klein z ∈ convexHull ℝ (range (actualOriginQuotientFanVertex S i t))}
    {g : Γ | ((g • T) ∩ K).Nonempty}.Finite := by
  intro T
  let _ := S.discrete
  let _ := S.free
  let v := actualOriginQuotientFanVertex S i t
  choose j f hV using actual_origin_quotient_fan_vertex_is_labelled S i t
  let A (k : Fin 3) := (f k : SL(2, ℝ)) * S.atlas.scaling (S.labels (j k))
  choose H hH hUniform using fun k : Fin 3 => actual_labelled_height_uniform_on_compact S
    (j k) K hK
  let B := {z : ℍ | klein z ∈ convexHull ℝ (range v) ∧ ∀ k, ((A k)⁻¹ • z).im ≤ H k}
  have hB : IsCompact B := actual_origin_ideal_hull_height_cut_compact v A H
    (fun k => (hH k).le) hV
  have hFinite := (properlyDiscontinuousSMul_iff.mp
    (inferInstance : ProperlyDiscontinuousSMul Γ ℍ)) hB hK
  apply hFinite.subset
  rintro g ⟨w,⟨z,hz,hMove⟩,hw⟩
  have hCap (k : Fin 3) : ((A k)⁻¹ • z).im ≤ H k := by
    have he : z = g⁻¹ • w := by rw [←hMove,inv_smul_smul]
    rw [he]
    change ((A k)⁻¹ • (((g⁻¹ : Γ) : SL(2, ℝ)) • w)).im ≤ H k
    have h := hUniform k w hw ((f k)⁻¹ * g⁻¹)
    change ((S.atlas.scaling (S.labels (j k)))⁻¹ •
      ((((f k)⁻¹ * g⁻¹ : Γ) : SL(2, ℝ)) • w)).im ≤ H k at h
    simpa only [A,mul_inv_rev,mul_smul,Subgroup.coe_mul,Subgroup.coe_inv] using h
  exact ⟨w,⟨z,⟨hz,hCap⟩,hMove⟩,hw⟩

end WP.V5.Brownian.BC
