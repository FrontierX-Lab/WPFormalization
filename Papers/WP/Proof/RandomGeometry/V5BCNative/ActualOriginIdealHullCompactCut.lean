import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginPositiveOrbits
import Papers.WP.Proof.Geometry.ActualIdealCornerStrips
import Mathlib.Analysis.Convex.Strict.Extreme

/-! A finitely sided physical ideal polygon becomes compact after imposing
one actual finite height cap at each original ideal corner. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups Topology
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicModel

namespace WP.V5.Brownian.BC

private theorem ideal_finite_hull_real_bounded (C : Set ℂ) (hC : C.Finite)
    (hD : C ⊆ closedBall (0 : ℂ) 1) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z : ℍ, klein z ∈ convexHull ℝ C → |z.re| ≤ R := by
  obtain ⟨R,hR⟩ := (hC.image (fun u => |idealVerticalCoordinate u|)).bddAbove
  let B := max R 0
  have hB : 0 ≤ B := le_max_right _ _
  let D : Set ℂ := {x | |x.re| ≤ B * (1 - x.im)}
  have hCD : C ⊆ D := by
    intro u hu
    change |u.re| ≤ B * (1 - u.im)
    by_cases hI : u = Complex.I
    · simp [hI]
    have hi := im_lt_one_of_closed_disk_ne_I u (by simpa using hD hu) hI
    have hLe : |idealVerticalCoordinate u| ≤ B := (hR ⟨u,hu,rfl⟩).trans (le_max_left _ _)
    rw [idealVerticalCoordinate,abs_div,abs_of_pos (sub_pos.mpr hi)] at hLe
    exact (div_le_iff₀ (sub_pos.mpr hi)).mp hLe
  have hCon : Convex ℝ D := by
    intro u hu v hv s t hs ht hst
    change |u.re| ≤ B * (1 - u.im) at hu
    change |v.re| ≤ B * (1 - v.im) at hv
    change |(s • u + t • v).re| ≤ B * (1 - (s • u + t • v).im)
    simp only [Complex.add_re,Complex.smul_re,Complex.add_im,Complex.smul_im,smul_eq_mul]
    calc
      |s*u.re+t*v.re| ≤ s*|u.re| + t*|v.re| := by
        simpa only [abs_mul,abs_of_nonneg hs,abs_of_nonneg ht] using abs_add_le (s*u.re) (t*v.re)
      _ ≤ s*(B*(1-u.im))+t*(B*(1-v.im)) :=
        add_le_add (mul_le_mul_of_nonneg_left hu hs) (mul_le_mul_of_nonneg_left hv ht)
      _ = B*(1-(s*u.im+t*v.im)) := by
        have he := congrArg (fun r : ℝ => B*r) hst
        nlinarith only [he]
  refine ⟨B,hB,fun z hz => ?_⟩
  have h := convexHull_min hCD hCon hz
  change |2*z.re/kleinDenom z| ≤ B*(1-(klein z).im) at h
  rw [klein_one_sub_im,abs_div,abs_of_pos (kleinDenom_pos z),abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),mul_div_assoc] at h
  have h' : 2*|z.re|/kleinDenom z ≤ B*2/kleinDenom z := by
    simpa only [mul_div_assoc] using h
  have he := (div_le_div_iff_of_pos_right (kleinDenom_pos z)).mp h'
  linarith only [he]

private theorem ideal_finite_hull_height_cut_avoids_infinity (C : Set ℂ) (hC : C.Finite)
    (hD : C ⊆ closedBall (0 : ℂ) 1) (H : ℝ) (hH : 0 ≤ H) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z : ℍ, klein z ∈ convexHull ℝ C → z.im ≤ H →
      (klein z).im ≤ 1 - ε := by
  obtain ⟨R,hR,hX⟩ := ideal_finite_hull_real_bounded C hC hD
  let D := R^2 + H^2 + 1
  have hD₀ : 0 < D := by dsimp [D]; positivity
  refine ⟨2/D,div_pos (by norm_num) hD₀,fun z hz hY => ?_⟩
  have hd : kleinDenom z ≤ D := by
    have hA : z.re^2 ≤ R^2 := by
      rw [←sq_abs z.re]
      exact (sq_le_sq₀ (abs_nonneg _) hR).mpr (hX z hz)
    have hB : z.im^2 ≤ H^2 := (sq_le_sq₀ z.im_pos.le hH).mpr hY
    dsimp only [kleinDenom,D]
    linarith only [hA,hB]
  have he := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (kleinDenom_pos z) hd
  rw [←klein_one_sub_im] at he
  linarith

private theorem finite_ideal_hull_mem_of_norm_one (C : Set ℂ)
    (hD : C ⊆ closedBall (0 : ℂ) 1) (u : ℂ) (hu : u ∈ convexHull ℝ C) (hn : ‖u‖ = 1) :
    u ∈ C := by
  have hSub := convexHull_min hD (convex_closedBall (0 : ℂ) 1)
  have h := StrictConvexSpace.sphere_subset_extremePoints_closedBall (0 : ℂ) one_ne_zero
    (show u ∈ sphere (0 : ℂ) 1 by simpa using hn)
  exact extremePoints_convexHull_subset ⟨hu,fun _ hx _ hy hz => h.2 (hSub hx) (hSub hy) hz⟩

/-- A true finite ideal hull with bounded height in an actual frame at each
corner is compact in the original upper half-plane. -/
theorem actual_origin_ideal_hull_height_cut_compact {ι : Type*} [Finite ι]
    (v : ι → ℂ) (Q : ι → SL(2, ℝ)) (H : ι → ℝ) (hH : ∀ j, 0 ≤ H j)
    (hFrame : ∀ j, v j = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (Q j)) Complex.I) :
    IsCompact {z : ℍ | klein z ∈ convexHull ℝ (range v) ∧ ∀ j, ((Q j)⁻¹ • z).im ≤ H j} := by
  let T := convexHull ℝ (range v)
  let X := {z : ℍ | klein z ∈ T ∧ ∀ j, ((Q j)⁻¹ • z).im ≤ H j}
  let K := closure (klein '' X)
  have hD : range v ⊆ closedBall (0 : ℂ) 1 := by
    rintro w ⟨j,rfl⟩
    rw [hFrame]
    exact kleinAction_maps_closedDisk _ (by simp)
  have hTD := convexHull_min hD (convex_closedBall (0 : ℂ) 1)
  have hCompT : IsCompact T := (finite_range v).isCompact_convexHull ℝ
  have hKT : K ⊆ T := closure_minimal (by rintro _ ⟨z,hz,rfl⟩; exact hz.1) hCompT.isClosed
  have hCompK := hCompT.of_isClosed_subset isClosed_closure hKT
  have hBall : K ⊆ ball (0 : ℂ) 1 := by
    intro u hu
    rw [mem_ball,dist_zero_right]
    have hun : ‖u‖ ≤ 1 := by simpa using hTD (hKT hu)
    apply lt_of_le_of_ne hun
    intro he
    obtain ⟨j,hj⟩ := finite_ideal_hull_mem_of_norm_one (range v) hD u (hKT hu) he
    let G := Matrix.SpecialLinearGroup.mapGL ℝ (Q j)
    let J := kleinAction G⁻¹
    let C := J '' range v
    have hCD : C ⊆ closedBall (0 : ℂ) 1 := by
      rintro k ⟨w,hw,rfl⟩
      exact kleinAction_maps_closedDisk _ (hD hw)
    obtain ⟨ε,hε,hCut⟩ := ideal_finite_hull_height_cut_avoids_infinity C
      ((finite_range v).image J) hCD (H j) (hH j)
    let B : Set ℂ := {w | w.im ≤ 1 - ε}
    have hClosed : IsClosed B := isClosed_le Complex.continuous_im continuous_const
    have hIncl : J '' (klein '' X) ⊆ B := by
      rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
      change (J (klein z)).im ≤ 1 - ε
      have hImg := kleinAction_image_convexHull_closed_exact G⁻¹ (range v) hD
      have hk : J (klein z) = klein ((Q j)⁻¹ • z) := by
        change kleinAction G⁻¹ (klein z) = _
        rw [show G⁻¹ = Matrix.SpecialLinearGroup.mapGL ℝ (Q j)⁻¹ from map_inv _ _ |>.symm]
        exact kleinAction_klein _ _
      rw [hk]
      apply hCut _ _ (hz.2 j)
      rw [←hk,←hImg]
      exact ⟨klein z,hz.1,rfl⟩
    have hJB : J u ∈ B := by
      have hS : klein '' X ⊆ closedBall (0 : ℂ) 1 := by
        rintro _ ⟨z,_,rfl⟩
        simpa using (klein_norm_lt_one z).le
      have hMem := Set.mem_image_of_mem J hu
      change J u ∈ J '' closure (klein '' X) at hMem
      rw [kleinAction_image_closure G⁻¹ _ hS] at hMem
      exact closure_minimal hIncl hClosed hMem
    have hI : J u = Complex.I := by
      rw [←hj,hFrame]
      exact kleinAction_inv_closedDisk G (by simp)
    change (J u).im ≤ 1 - ε at hJB
    rw [hI,Complex.I_im] at hJB
    linarith
  have hInv : IsCompact ((Subtype.val : ball (0 : ℂ) 1 → ℂ) ⁻¹' K) :=
    Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hCompK
      (fun u hu => ⟨⟨u,hBall hu⟩,rfl⟩)
  have hXClosed : IsClosed X := by
    have he : X = (klein ⁻¹' T) ∩ ⋂ j, {z : ℍ | ((Q j)⁻¹ • z).im ≤ H j} := by
      ext z
      simp [X]
    rw [he]
    refine (hCompT.isClosed.preimage continuous_klein).inter (isClosed_iInter fun j => ?_)
    exact isClosed_le (UpperHalfPlane.continuous_im.comp (continuous_const_smul _)) continuous_const
  apply (hInv.image kleinHomeomorph.symm.continuous).of_isClosed_subset hXClosed
  intro z hz
  refine ⟨kleinHomeomorph z,subset_closure ⟨z,hz,rfl⟩,kleinHomeomorph.symm_apply_apply z⟩

end WP.V5.Brownian.BC
