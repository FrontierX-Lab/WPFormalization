import Papers.WP.Proof.Geometry.ActualBoundaryBandAtContact
import Papers.WP.Proof.Geometry.HyperbolicDisplacementCoordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! At first contact the original waist periods have bounded displacement
at their physical front. Products of the contact periods retain that bound. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Metric MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Stage1.FermiCollar

open WP.Geometry.HyperbolicModel Axial Classification CyclicCoordinates
open WP.Geometry.HyperbolicCompactCore

private theorem cosh_sub_one_eq_twice_sinh_half_sq (L : ℝ) :
    Real.cosh L - 1 = 2 * Real.sinh (L / 2) ^ 2 := by
  have h := Real.cosh_two_mul (L / 2)
  rw [show 2 * (L / 2) = L by ring] at h
  linarith only [h,Real.cosh_sq_sub_sinh_sq (L / 2)]

private theorem mul_sinh_le_sinh_mul (k t : ℝ) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    k * Real.sinh t ≤ Real.sinh (k * t) := by
  let f (x : ℝ) := Real.sinh (k * x) - k * Real.sinh x
  have hF (x : ℝ) : HasDerivAt f (k * (Real.cosh (k * x) - Real.cosh x)) x := by
    have h₁ := (Real.hasDerivAt_sinh (k * x)).comp x ((hasDerivAt_id x).const_mul k)
    have h₂ := (Real.hasDerivAt_sinh x).const_mul k
    convert h₁.sub h₂ using 1
    · rfl
    · rw [mul_one]
      ring
  have hCont : Continuous f := by dsimp only [f]; fun_prop
  have hMono : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont.continuousOn
      (fun x _ => (hF x).hasDerivWithinAt.differentiableWithinAt)
    intro x hx
    rw [(hF x).deriv]
    have hx' : 0 ≤ x := interior_subset hx
    have hk' : 0 ≤ k := zero_le_one.trans hk
    have hLe : x ≤ k * x := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hk hx'
    have hCos : Real.cosh x ≤ Real.cosh (k * x) := by
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg hx',abs_of_nonneg (mul_nonneg hk' hx')]
      exact hLe
    exact mul_nonneg hk' (sub_nonneg.mpr hCos)
  have h := hMono (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) (mem_Ici.mpr ht) ht
  simpa only [f,mul_zero,Real.sinh_zero,sub_zero,sub_nonneg] using h

/-- Hyperbolic displacement at the actual Fermi front is bounded by its
angular length for one complete turn. -/
theorem actual_waist_displacement_le_front_length
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (x : ℍ) :
    dist x (A • x) ≤ translationLength A *
      Real.cosh (infDist x (range (hyperbolicAxis A hA))) := by
  let d := dist x (A • x)
  let ℓ := translationLength A
  let ρ := infDist x (range (hyperbolicAxis A hA))
  let k := Real.cosh ρ
  have hd : 0 ≤ d := dist_nonneg
  have hℓ : 0 < ℓ := translationLength_pos A hA
  have hk : 1 ≤ k := Real.one_le_cosh ρ
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have hK : k ^ 2 = 1 + (coordinates A hA x).1 ^ 2 := by
    have hρ : Real.sinh ρ = |(coordinates A hA x).1| := by
      change Real.sinh (infDist x (range (hyperbolicAxis A hA))) = _
      rw [infDist_hyperbolicAxis,Real.sinh_arsinh]
    have he := Real.cosh_sq_sub_sinh_sq ρ
    rw [hρ,sq_abs] at he
    linarith only [he]
  have hD : Real.sinh (d / 2) ^ 2 = (Real.sinh (ℓ / 2) * k)^2 := by
    have hCos : Real.cosh d = Real.cosh ℓ +
        (Real.cosh ℓ - 1) * (coordinates A hA x).1 ^ 2 :=
      cosh_hyperbolic_displacement A hA x
    linear_combination (norm := ring)
      - (cosh_sub_one_eq_twice_sinh_half_sq d) / 2 +
      hCos / 2 +
      (cosh_sub_one_eq_twice_sinh_half_sq ℓ) * (1 + (coordinates A hA x).1 ^ 2) / 2 -
      hK * Real.sinh (ℓ / 2) ^ 2
  have hS : Real.sinh (d / 2) = Real.sinh (ℓ / 2) * k := by
    apply (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity))
      (mul_nonneg (Real.sinh_nonneg_iff.mpr (by positivity)) hk')).mp
    exact hD
  have hBound := mul_sinh_le_sinh_mul k (ℓ / 2) hk (by positivity)
  have hHalf : d / 2 ≤ k * (ℓ / 2) := Real.sinh_le_sinh.mp (by
    rw [hS,mul_comm (Real.sinh (ℓ / 2))]
    exact hBound)
  change d ≤ ℓ * k
  linarith only [hHalf,mul_div_assoc k ℓ 2,mul_comm k ℓ]

/-- The exact product of two original waist period elements has length
bounded by the sum of their physical front lengths at one common point. -/
theorem actual_waist_period_product_length_le_front_lengths
    (A B : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (hB : 2 < |Matrix.trace B.val|)
    (x : ℍ) (r : ℝ) (hxA : infDist x (range (hyperbolicAxis A hA)) ≤ r)
    (hxB : infDist x (range (hyperbolicAxis B hB)) ≤ r) :
    translationLength (A * B) ≤ (translationLength A + translationLength B) * Real.cosh r := by
  have hr : 0 ≤ r := infDist_nonneg.trans hxA
  have hF (D : SL(2, ℝ)) (hD : 2 < |Matrix.trace D.val|)
      (h : infDist x (range (hyperbolicAxis D hD)) ≤ r) :
      dist x (D • x) ≤ translationLength D * Real.cosh r := by
    have hC : Real.cosh (infDist x (range (hyperbolicAxis D hD))) ≤ Real.cosh r :=
      Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg infDist_nonneg,abs_of_nonneg hr])
    exact (actual_waist_displacement_le_front_length D hD x).trans
      (mul_le_mul_of_nonneg_left hC (translationLength_pos D hD).le)
  calc
    _ ≤ dist x ((A * B) • x) := translationLength_le_displacement (A * B) x
    _ ≤ dist x (A • x) + dist x (B • x) := by
      rw [mul_smul]
      exact (dist_triangle x (A • x) (A • (B • x))).trans_eq (by
        rw [(isometry_smul ℍ A).dist_eq])
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (hF A hA hxA) (hF B hB hxB)

private theorem abs_distance_le_angular_length (d a k : ℝ) (hd : 0 ≤ d) (hk : 1 ≤ k)
    (hCos : Real.cosh d - 1 = k ^ 2 * (Real.cosh a - 1)) : d ≤ k * |a| := by
  have hk' : 0 ≤ k := zero_le_one.trans hk
  rw [cosh_sub_one_eq_twice_sinh_half_sq d,cosh_sub_one_eq_twice_sinh_half_sq a] at hCos
  have hSq : Real.sinh (d / 2)^2 = (k * Real.sinh (|a| / 2))^2 := by
    have hS := cosh_sub_one_eq_twice_sinh_half_sq |a|
    have hA := cosh_sub_one_eq_twice_sinh_half_sq a
    rw [Real.cosh_abs] at hS
    have he : Real.sinh (a / 2)^2 = Real.sinh (|a| / 2)^2 := by linarith only [hS,hA]
    rw [he] at hCos
    nlinarith only [hCos]
  have hSinh : Real.sinh (d / 2) = k * Real.sinh (|a| / 2) :=
    (sq_eq_sq₀ (Real.sinh_nonneg_iff.mpr (by positivity))
      (mul_nonneg hk' (Real.sinh_nonneg_iff.mpr (by positivity)))).mp hSq
  have hHalf : d / 2 ≤ k * (|a| / 2) := Real.sinh_le_sinh.mp (by
    rw [hSinh]
    exact mul_sinh_le_sinh_mul k (|a| / 2) hk (by positivity))
  linarith only [hHalf,mul_div_assoc k |a| 2]

/-- The distance along a fixed physical side of an actual Fermi front is
bounded by the angular displacement measured with that front's density. -/
theorem actual_fermi_front_angular_displacement_le
    (A : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (x y : ℍ)
    (hxy : (coordinates A hA x).1 = (coordinates A hA y).1) :
    dist x y ≤ Real.cosh (infDist x (range (hyperbolicAxis A hA))) *
      |(coordinates A hA y).2 - (coordinates A hA x).2| := by
  let Q := (conjugator A hA)⁻¹
  let a := (coordinates A hA y).2 - (coordinates A hA x).2
  let k := Real.cosh (infDist x (range (hyperbolicAxis A hA)))
  let v := (coordinates A hA x).1
  have he : Q • y = diagonal a • (Q • x) := by
    apply planeCoordinates.injective
    rw [planeCoordinates_diagonal]
    change coordinates A hA y = (v,(coordinates A hA x).2 + a)
    exact Prod.ext hxy.symm (by dsimp only [a]; ring)
  have hD : dist x y = dist (Q • x) (diagonal a • (Q • x)) := by
    rw [← he,(isometry_smul ℍ Q).dist_eq]
  have hK : k ^ 2 = 1 + v^2 := by
    have hρ : Real.sinh (infDist x (range (hyperbolicAxis A hA))) = |v| := by
      rw [infDist_hyperbolicAxis,Real.sinh_arsinh]
    have h := Real.cosh_sq_sub_sinh_sq (infDist x (range (hyperbolicAxis A hA)))
    rw [hρ,sq_abs] at h
    change Real.cosh (infDist x (range (hyperbolicAxis A hA)))^2 = 1 + v^2
    linarith only [h]
  apply abs_distance_le_angular_length _ _ _ dist_nonneg (Real.one_le_cosh _)
  rw [hD,cosh_diagonal_displacement]
  change Real.cosh a + (Real.cosh a - 1) * v^2 - 1 = k ^ 2 * (Real.cosh a - 1)
  rw [hK]
  ring

/-- At a returning same-side contact, the two original deck words formed
by adjacent period translates have combined length at most one front turn. -/
theorem actual_returning_contact_floor_words_le_front
    (A G : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (x : ℍ)
    (hSide : (coordinates A hA x).1 = (coordinates A hA (G⁻¹ • x)).1) :
    let n := ⌊((coordinates A hA x).2 - (coordinates A hA (G⁻¹ • x)).2) / translationLength A⌋;
      translationLength (A ^ n * G⁻¹) + translationLength (A ^ (n + 1) * G⁻¹) ≤
        translationLength A * Real.cosh (infDist x (range (hyperbolicAxis A hA))) := by
  let y := G⁻¹ • x
  let k := Real.cosh (infDist x (range (hyperbolicAxis A hA)))
  let l := translationLength A
  let t := ((coordinates A hA x).2 - (coordinates A hA y).2) / l
  let n := ⌊t⌋
  have hl : 0 < l := translationLength_pos A hA
  have hLeft := (le_div_iff₀ hl).mp (Int.floor_le t)
  have hRight := (div_lt_iff₀ hl).mp (Int.lt_floor_add_one t)
  let ω (j : ℤ) := (coordinates A hA y).2 + (j : ℝ) * l - (coordinates A hA x).2
  have h₀ : ω n ≤ 0 := by dsimp only [ω]; linarith
  have h₁ : 0 ≤ ω (n + 1) := by dsimp only [ω]; rw [Int.cast_add,Int.cast_one]; linarith
  have hLen (j : ℤ) : translationLength (A ^ j * G⁻¹) ≤ k * |ω j| := by
    apply (translationLength_le_displacement _ x).trans
    rw [mul_smul]
    have hSame : (coordinates A hA x).1 = (coordinates A hA (A ^ j • y)).1 := by
      rw [coordinates_zpow]
      exact hSide
    have h := actual_fermi_front_angular_displacement_le A hA x (A ^ j • y) hSame
    rw [coordinates_zpow] at h
    exact h
  exact (add_le_add (hLen n) (hLen (n + 1))).trans_eq (by
    rw [abs_of_nonpos h₀,abs_of_nonneg h₁,← mul_add]
    dsimp only [ω]
    rw [Int.cast_add,Int.cast_one]
    ring)

/-- At a returning same-side contact, the two original deck words formed
by adjacent period translates have combined length at most one front turn. -/
theorem exists_actual_returning_contact_words_le_front
    (A G : SL(2, ℝ)) (hA : 2 < |Matrix.trace A.val|) (x : ℍ)
    (hSide : (coordinates A hA x).1 = (coordinates A hA (G⁻¹ • x)).1) :
    ∃ n : ℤ,
      translationLength (A ^ n * G⁻¹) + translationLength (A ^ (n + 1) * G⁻¹) ≤
        translationLength A * Real.cosh (infDist x (range (hyperbolicAxis A hA))) := by
  refine ⟨⌊((coordinates A hA x).2 - (coordinates A hA (G⁻¹ • x)).2) / translationLength A⌋,?_⟩
  exact actual_returning_contact_floor_words_le_front A G hA x hSide

end WP.V5.Stage1.FermiCollar
