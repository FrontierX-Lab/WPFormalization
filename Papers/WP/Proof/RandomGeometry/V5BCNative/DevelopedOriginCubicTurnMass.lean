import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedArcTurnAngles
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicRedCornerOrder

/-! A full visit to an original trivalent vertex contributes total
angular area π in the true red development. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

open Set Metric
open scoped UpperHalfPlane MatrixGroups BigOperators
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.EuclideanConvexFan
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation

/-- Any three marked actual root frames at one original cubic center
read the same positive angular turns with exact total mass π. In
particular their offsets within the root period can be chosen freely. -/
theorem actual_finite_cubic_marked_turning_mass_eq_pi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (v : Vertex (.inl t.val))
    (d : R.cusps.lift.group) (y : ℍ) (δ : Fin 3 → R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    let S (j : Fin 3) := P⁻¹*(δ j:SL(2,ℝ))
    let z (j : Fin 3) := S j • y
    let M (j k : Fin 3) := S k * (S j)⁻¹
    let phi (j k : Fin 3) := redArcEndpointAngle (redArcPhysicalCenter (M j k)) (z j)
    (∀ j, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (G j) = Complex.I ∧
      z j ∈ frontier (originHeightCell Δ P)) →
    (∀ j, M j (j+1) 1 0 ≠ 0 ∧ M j (j+2) 1 0 ≠ 0 ∧
      phi j (j+1)-phi j (j+2) ∈ Ioo (0:ℝ) Real.pi) ∧
    (∑ j : Fin 3, (phi j (j+1)-phi j (j+2))) = Real.pi := by
  intro Δ P G S z M phi hδ
  have hAct (j k : Fin 3) : M j k • z j = z k := by
    dsimp only [M,z]
    rw [mul_smul,inv_smul_smul]
  have hDeck (j k : Fin 3) : M j k = inFrame P ((δ k*(δ j)⁻¹:Δ):SL(2,ℝ)) := by
    simp only [M,S,inFrame,mul_inv_rev,inv_inv,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hCell (j : Fin 3) : z j ∈ originHeightCell Δ P :=
    ((finiteOrigin_actual_red_frontier_iff_deck_tie t R (z j)).mp (hδ j).2).1
  have hIm (j k : Fin 3) : (z k).im = (z j).im := by
    have h₁ := hCell j (δ k*(δ j)⁻¹)
    have h₂ := hCell k (δ j*(δ k)⁻¹)
    rw [←hDeck j k,hAct] at h₁
    rw [←hDeck k j,hAct] at h₂
    exact le_antisymm h₁ h₂
  have hNorm (j : Fin 3) : ‖G j‖ = 1 := finiteOriginKleinTileCorner_norm t R (v,d) j
  have hClosed (j : Fin 3) : G j ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (hNorm j).le
  have hInv (j k : Fin 3) : M k j = (M j k)⁻¹ := by
    simp only [M,mul_inv_rev,inv_inv]
  have hPole (j k : Fin 3) : originKleinPole (M j k) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (G k) := by
    have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
    have h := kleinAction_inv_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ (S k)) (hClosed k)
    have hQ : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S k)) (G k) = Complex.I := (hδ k).1
    rw [hQ,←map_inv] at h
    rw [originKleinPole_eq_actual_ideal_point,←hInv,
      show M k j = S j*(S k)⁻¹ from rfl,slKleinAction_mul_closed _ _ hI,h]
  have hOrd (j : Fin 3) : 0 < orient Complex.I (originKleinPole (M j (j+1)))
      (originKleinPole (M j (j+2))) := by
    have h := (kleinAction_orient_sign_closed (Matrix.SpecialLinearGroup.mapGL ℝ (S j))
      (G j) (G (j+1)) (G (j+2)) (hNorm j).le (hNorm (j+1)).le (hNorm (j+2)).le).1
    have hP : (Matrix.SpecialLinearGroup.mapGL ℝ (S j)).val.det = 1 := (S j).det_coe
    have he : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (G j) = Complex.I := (hδ j).1
    rw [hPole,hPole,←he]
    exact h.mpr (by simpa only [hP,one_pow,one_mul] using finiteOriginKleinTileCorner_orient_pos t R (v,d) j)
  have hL (j : Fin 3) : M j (j+1) 1 0 ≠ 0 := by
    intro h
    have he := hOrd j
    rw [originPole_eq_I_of_lower_zero _ h,orient] at he
    simp [cross] at he
  have hR (j : Fin 3) : M j (j+2) 1 0 ≠ 0 := by
    intro h
    have he := hOrd j
    rw [originPole_eq_I_of_lower_zero _ h,orient] at he
    simp [cross] at he
  have hPos (j : Fin 3) : 0 < phi j (j+1)-phi j (j+2) :=
    sub_pos.mpr (redArcEndpointAngle_lt_of_center_lt (z j)
      (smaller_abscissa_of_ideal_corner_order (M j (j+1)) (M j (j+2)) (hL j) (hR j) (hOrd j)))
  have hBound (j : Fin 3) : phi j (j+1)-phi j (j+2) < Real.pi := by
    have h₁ : phi j (j+1) < Real.pi/2 := Real.arctan_lt_pi_div_two _
    have h₂ : -(Real.pi/2) < phi j (j+2) := Real.neg_pi_div_two_lt_arctan _
    linarith only [h₁,h₂]
  refine ⟨fun j => ⟨hL j,hR j,hPos j,hBound j⟩,?_⟩
  have hAnti (j k : Fin 3) (hk : M j k 1 0 ≠ 0) :
      phi k j = -phi j k := by
    have hp : (M j k • z j).im = (z j).im := by rw [hAct,hIm]
    have h := redArcEndpointAngle_inverse (M j k) (z j) hk hp
    rw [←hInv,hAct] at h
    exact h
  have h01 : M 0 1 1 0 ≠ 0 := hL 0
  have h12 : M 1 2 1 0 ≠ 0 := hL 1
  have h20 : M 2 0 1 0 ≠ 0 := hL 2
  have hPos₀ : 0 < phi 0 1-phi 0 2 := hPos 0
  have hPos₁ : 0 < phi 1 2-phi 1 0 := hPos 1
  have hPos₂ : 0 < phi 2 0-phi 2 1 := hPos 2
  have hA₀ := hAnti 2 0 h20
  have hA₁ := hAnti 0 1 h01
  have hA₂ := hAnti 1 2 h12
  have hP : 0 < phi 0 1+phi 1 2+phi 2 0 := by
    rw [hA₀] at hPos₀
    rw [hA₁] at hPos₁
    rw [hA₂] at hPos₂
    linarith only [hPos₀,hPos₁,hPos₂]
  have hProd : M 2 0*(M 1 2*M 0 1) = 1 := by dsimp only [M]; group
  have hT₀ : (M 0 1 • z 0).im = (z 0).im := by rw [hAct,hIm]
  have hT₁ : (M 1 2 • (M 0 1 • z 0)).im = (M 0 1 • z 0).im := by rw [hAct,hAct,hIm]
  have hT₂ : (M 2 0 • (M 1 2 • (M 0 1 • z 0))).im = (M 1 2 • (M 0 1 • z 0)).im := by
    rw [hAct,hAct,hAct,hIm]
  have h := redArcEndpointAngle_three_cycle (M 0 1) (M 1 2) (M 2 0) (z 0)
    h01 h12 h20 hProd hT₀ hT₁ hT₂
  simp only [hAct] at h
  have hQ : phi 0 1+phi 1 2+phi 2 0 = Real.pi/2 := h hP
  rw [Fin.sum_univ_three]
  change phi 0 1-phi 0 2+(phi 1 2-phi 1 0)+(phi 2 0-phi 2 1) = Real.pi
  rw [hA₀,hA₁,hA₂]
  linarith only [hQ]

/-- The three original red corners of the same physical cubic vertex
give positive turns with sum π. The phases come from the exact SL
transitions of its three marked original root lifts. -/
theorem actual_finite_cubic_red_turning_mass_eq_pi (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v : Vertex (.inl t.val)) (ab : ℝ × ℝ)
    (hv : vertexAngles (.inl t.val) v = some ab) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let G := finiteOriginKleinTileCorner t R (v,d)
    ∃ (y : ℍ) (δ : Fin 3 → Δ),
      finiteOriginKleinDualCenter t R (v,d) = klein y ∧
      let S (j : Fin 3) := P⁻¹*(δ j:SL(2,ℝ))
      let z (j : Fin 3) := S j • y
      let M (j k : Fin 3) := S k * (S j)⁻¹
      let phi (j k : Fin 3) := redArcEndpointAngle (redArcPhysicalCenter (M j k)) (z j)
      (∀ j, kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (S j)) (G j) = Complex.I ∧
        z j ∈ frontier (originHeightCell Δ P)) ∧
      (∀ j, M j (j+1) 1 0 ≠ 0 ∧ M j (j+2) 1 0 ≠ 0 ∧
        phi j (j+1)-phi j (j+2) ∈ Ioo (0:ℝ) Real.pi) ∧
      (∑ j : Fin 3, (phi j (j+1)-phi j (j+2))) = Real.pi := by
  intro Δ P G
  obtain ⟨y,_,_,hy,_,_,_,_⟩ :=
    actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hv d 0
  have he (j : Fin 3) : ∃ δ : Δ,
      let S := P⁻¹*(δ:SL(2,ℝ))
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ S) (G j) = Complex.I ∧
        S • y ∈ frontier (originHeightCell Δ P) := by
    obtain ⟨y',_,δ,hy',_,hPole,hFront,_⟩ :=
      actual_finite_cubic_corner_two_red_sides_in_order t R hN v ab hv d j
    have hY : y' = y := klein_injective (hy'.symm.trans hy)
    exact ⟨δ,hPole,hY ▸ hFront⟩
  choose δ hδ using he
  obtain ⟨hLocal,hTotal⟩ := actual_finite_cubic_marked_turning_mass_eq_pi t R v d y δ hδ
  exact ⟨y,δ,hy,hδ,hLocal,hTotal⟩

end WP.V5.Brownian.BC
