import Papers.WP.Proof.Local.GenuineCutModuli.PeriodicHorocycleDirection
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCuspUnitFrame
import Papers.WP.Proof.Topology.PlanarDiskCollarGerm

/-! A reflection in the exact original filled cusp disk reverses the
literal lifted horocycles, so it cannot be an oriented marking germ. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 900000

open Set Function Metric Topology Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Local.FN WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.CuspEuclideanArea WP.V5.Spectral.UniformCusps
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)
open WP.Topology.PlanarDiskCollarGerm

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]

private theorem expDisk_reflected_re (x y : ℝ) :
    expDisk ⟨-x,y⟩ = conj (expDisk ⟨x,y⟩) := by
  simp only [expDisk,Function.Periodic.qParam,Complex.ofReal_one,div_one,← Complex.exp_conj]
  apply congrArg Complex.exp
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem signMap_negative_zero_eq_conj (z : ℂ) :
    signMap (-1) 0 z = conj z := by
  rw [signMap,ite_eq_right (by decide : (-1 : ℤ) ≠ 1)]
  change (AddCircle.toCircle (0 : UnitAddCircle) : ℂ)*conj z = _
  simp

/-- The only signed chart germ of an oriented original lift is the positive
one. The proof compares the whole sufficiently deep actual horoball. -/
theorem original_filled_cusp_disk_sign_eq_one
    (c : ParabolicCuspClass Δ) (a : ℝ) (ha : 0 < a) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (H : FilledPoint Δ ≃ₜ FilledPoint Δ) (G : ℍ ≃ₜ ℍ) (hG : IsotopicToIdentity G)
    (hLift : ∀ x, oldPoint Δ (OrbitSurface.projection Δ (G x)) =
      H (oldPoint Δ (OrbitSurface.projection Δ x)))
    (hDisk : ∀ z ∈ closedBall (0 : ℂ) a,
      H ((centerFilledChart Δ c).symm z) = (centerFilledChart Δ c).symm (signMap s 0 z)) :
    s = 1 := by
  rcases hs with h | rfl
  · exact h
  exfalso
  let Y := max (uniformHeight fillCut) (max 0 (-Real.log a / (2*Real.pi))) + 1
  have hY₀ : 0 < Y := by
    have he := (le_max_left (0 : ℝ) (-Real.log a / (2*Real.pi))).trans
      (le_max_right (uniformHeight fillCut) (max 0 (-Real.log a / (2*Real.pi))))
    dsimp only [Y]
    linarith
  have hY₁ : uniformHeight fillCut < Y := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hY₂ : -Real.log a/(2*Real.pi) < Y :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _)
  let P := classUnitFrame Δ c
  let : PreconnectedSpace (Ici Y) := isPreconnected_iff_preconnectedSpace.mp (convex_Ici Y).isPreconnected
  let X := ℝ × Ici Y
  let w (z : X) : ℍ := ⟨⟨z.1,z.2.val⟩,hY₀.trans_le z.2.property⟩
  let reflect (z : X) : X := (-z.1,z.2)
  let u (z : X) := P • w z
  have hW : Continuous w := by
    apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    have h : (fun z : X => (w z : ℂ)) =
        (fun z => (z.1 : ℂ) + (z.2.val : ℂ) * Complex.I) := by
      funext z
      apply Complex.ext <;> simp [w]
    change Continuous (fun z : X => (w z : ℂ))
    rw [h]
    exact (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_snd)).mul_const Complex.I)
  have hU : Continuous u := (continuous_const_smul P).comp hW
  have hReflect : Continuous reflect := continuous_fst.neg.prodMk continuous_snd
  have hHeight (z : X) : uniformHeight fillCut < ((((1 : Δ) : SL(2,ℝ)) * P)⁻¹ • u z).im := by
    simp only [Subgroup.coe_one,one_mul,u,inv_smul_smul]
    exact hY₁.trans_le z.2.property
  have hRead (z : X) : (centerFilledChart Δ c).symm (expDisk ⟨z.1,z.2.val⟩) =
      oldPoint Δ (OrbitSurface.projection Δ (u z)) := by
    have h := (centerFilledChart Δ c).left_inv
      (oldPoint_mem_center_source_of_unit_height Δ c 1 (u z) (hHeight z))
    rw [class_center_coordinate_all_decks Δ c 1 (u z) (hHeight z)] at h
    have hE : ((((1 : Δ) : SL(2,ℝ)) * classUnitFrame Δ c)⁻¹) • u z = w z := by
      change ((((1 : Δ) : SL(2,ℝ)) * P)⁻¹) • (P • w z) = w z
      simp only [Subgroup.coe_one,one_mul,inv_smul_smul]
    rw [hE] at h
    exact h
  have hSmall (z : X) : expDisk ⟨z.1,z.2.val⟩ ∈ closedBall (0 : ℂ) a := by
    rw [mem_closedBall_zero_iff,expDisk_norm,show (⟨z.1,z.2.val⟩ : ℂ).im = z.2.val from rfl]
    have hDen : 0 < 2*Real.pi := mul_pos (by norm_num) Real.pi_pos
    have hLt : -Real.log a < z.2.val*(2*Real.pi) :=
      (div_lt_iff₀ hDen).mp (hY₂.trans_le z.2.property)
    rw [← Real.exp_log ha]
    exact Real.exp_le_exp.mpr (by linarith)
  have hMap (z : X) :
      OrbitSurface.projection Δ (G (u z)) = OrbitSurface.projection Δ (u (reflect z)) := by
    apply Sum.inl_injective (β := ParabolicCuspClass Δ)
    change oldPoint Δ (OrbitSurface.projection Δ (G (u z))) =
      oldPoint Δ (OrbitSurface.projection Δ (u (reflect z)))
    rw [hLift,← hRead z,← hRead (reflect z),hDisk _ (hSmall z),signMap_negative_zero_eq_conj]
    exact congrArg (centerFilledChart Δ c).symm (expDisk_reflected_re z.1 z.2.val).symm
  let z₀ : X := (0,⟨Y,mem_Ici.mpr le_rfl⟩)
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp (hMap z₀).symm
  let Q := (d : SL(2,ℝ))*P
  have hSame : G ∘ u = (fun z : X => d • u (reflect z)) := by
    apply (OrbitSurface.projection_isCoveringMap Δ).eq_of_comp_eq (G.continuous.comp hU)
      ((continuous_const_smul (d : SL(2,ℝ))).comp (hU.comp hReflect)) _ z₀ hd.symm
    funext z
    exact (hMap z).trans (OrbitSurface.projection_smul Δ d (u (reflect z))).symm
  let r := Real.log Y
  have hYexp : Real.exp r = Y := Real.exp_log hY₀
  have hLine (x : ℝ) : G (P • horizontal 1 (Real.exp r) (Real.exp_pos r) x) =
      Q • horizontal 1 (Real.exp r) (Real.exp_pos r) (-x) := by
    let q : X := (x,⟨Y,mem_Ici.mpr le_rfl⟩)
    have h : G (u q) = (d : SL(2,ℝ)) • u (reflect q) := congrFun hSame q
    simpa only [u,reflect,w,Q,q,mul_smul,horizontal,hYexp,mul_one] using h
  let z : X := (0,⟨Y+1,mem_Ici.mpr (le_add_of_nonneg_right zero_le_one)⟩)
  have hAbove : r < Real.log (P⁻¹ • u z).im := by
    rw [show P⁻¹ • u z = w z from inv_smul_smul _ _]
    exact Real.log_lt_log hY₀ (lt_add_one Y)
  have hAboveG : r < Real.log (Q⁻¹ • G (u z)).im := by
    have hz : G (u z) = (d : SL(2,ℝ)) • u (reflect z) := congrFun hSame z
    rw [hz]
    rw [show (Q⁻¹ : SL(2,ℝ)) • ((d : SL(2,ℝ)) • u (reflect z)) = w (reflect z) by
      simp only [Q,mul_inv_rev,mul_smul,inv_smul_smul,u]]
    exact Real.log_lt_log hY₀ (lt_add_one Y)
  apply (actual_positive_horocycle_period_not_reversed P Q G hG r r 1 1 zero_lt_one zero_lt_one
    (fun x => -x) continuous_neg neg_injective hLine (u z) hAbove hAboveG)
  intro x
  ring

end WP.V5.Local.MarkedReference
