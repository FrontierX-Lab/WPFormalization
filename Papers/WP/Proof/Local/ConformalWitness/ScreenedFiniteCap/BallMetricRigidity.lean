import Papers.WP.Proof.Geometry.KleinHomeomorph
import Papers.WP.Proof.Geometry.GeodesicMetricReflection
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! Distance rigidity in the original hyperbolic metric, used for reversing
the rooted-ball projection at each ordinary local sheet. -/

noncomputable section
set_option autoImplicit false

open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.Geometry.HyperbolicGaussBonnet

private def kleinDot (u v : ℂ) : ℝ := u.re * v.re + u.im * v.im

private theorem kleinDot_eq_normSq (z : ℂ) : kleinDot z z = Complex.normSq z :=
  (Complex.normSq_apply z).symm

private def kleinHeight (x : ℍ) : ℝ := kleinDenom x / (2 * x.im)

private theorem kleinHeight_pos (x : ℍ) : 0 < kleinHeight x :=
  div_pos (kleinDenom_pos x) (by positivity)

private theorem kleinHeight_eq_cosh (x : ℍ) :
    kleinHeight x = Real.cosh (dist x UpperHalfPlane.I) := by
  rw [UpperHalfPlane.cosh_dist']
  simp [kleinHeight, kleinDenom]

private theorem cosh_dist_klein (x y : ℍ) :
    Real.cosh (dist x y) =
      kleinHeight x * kleinHeight y * (1 - kleinDot (klein x) (klein y)) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [kleinHeight, kleinDot, klein]
  have hx := (kleinDenom_pos x).ne'
  have hy := (kleinDenom_pos y).ne'
  field_simp [x.im_ne_zero, y.im_ne_zero, hx, hy]
  simp only [kleinDenom]
  ring

private theorem kleinHeight_sq_mul (x : ℍ) :
    kleinHeight x ^ 2 * (1 - Complex.normSq (klein x)) = 1 := by
  rw [klein_normSq_identity]
  unfold kleinHeight
  field_simp [x.im_ne_zero, (kleinDenom_pos x).ne']
  norm_num

private theorem kleinHeight_eq_of_normSq {x y : ℍ}
    (h : Complex.normSq (klein x) = Complex.normSq (klein y)) :
    kleinHeight x = kleinHeight y := by
  have hx := kleinHeight_sq_mul x
  have hy := kleinHeight_sq_mul y
  rw [← h] at hy
  apply (sq_eq_sq₀ (kleinHeight_pos x).le (kleinHeight_pos y).le).mp
  apply mul_right_cancel₀ (show 1 - Complex.normSq (klein x) ≠ 0 by
    intro hn
    rw [hn, mul_zero] at hx
    exact zero_ne_one hx)
  exact hx.trans hy.symm

private theorem klein_eq_zero (x : ℍ) : klein x = 0 ↔ x = UpperHalfPlane.I := by
  have hI : klein UpperHalfPlane.I = 0 := by
    apply Complex.ext <;> norm_num [klein, kleinDenom]
  rw [← hI, klein_injective.eq_iff]

private theorem kleinDot_eq_of_dist {x y x' y' : ℍ}
    (hx : dist x UpperHalfPlane.I = dist x' UpperHalfPlane.I)
    (hy : dist y UpperHalfPlane.I = dist y' UpperHalfPlane.I)
    (hxy : dist x y = dist x' y') :
    kleinDot (klein x) (klein y) = kleinDot (klein x') (klein y') := by
  have h := cosh_dist_klein x y
  rw [hxy, cosh_dist_klein x' y', kleinHeight_eq_cosh x, kleinHeight_eq_cosh y, hx, hy,
    ← kleinHeight_eq_cosh x', ← kleinHeight_eq_cosh y'] at h
  have hprod : kleinHeight x' * kleinHeight y' ≠ 0 :=
    mul_ne_zero (kleinHeight_pos x').ne' (kleinHeight_pos y').ne'
  exact (sub_right_inj.mp (mul_left_cancel₀ hprod h)).symm

/-- Points in any neighborhood of the hyperbolic origin can be chosen
on two independent literal Klein-coordinate directions. -/
private theorem exists_klein_test_axes (U : Set ℍ) (hU : IsOpen U) (hI : UpperHalfPlane.I ∈ U) :
    ∃ s : ℝ, 0 < s ∧ ∃ x ∈ U, ∃ y ∈ U, klein x = ⟨s, 0⟩ ∧ klein y = ⟨0, s⟩ := by
  have hzero : (0 : ℂ) ∈ klein '' U :=
    ⟨UpperHalfPlane.I, hI, (klein_eq_zero _).mpr rfl⟩
  have hOpen : IsOpen (klein '' U) := by
    have hEq : klein '' U =
        (Subtype.val : ball (0 : ℂ) 1 → ℂ) '' (kleinHomeomorph '' U) := by
      rw [Set.image_image]
      rfl
    rw [hEq]
    exact isOpen_ball.isOpenMap_subtype_val _ (kleinHomeomorph.isOpenMap _ hU)
  obtain ⟨e, he, hsub⟩ := Metric.isOpen_iff.mp hOpen 0 hzero
  let s := e / 2
  have hs : 0 < s := half_pos he
  have hlt : s < e := half_lt_self he
  have h₁ : (⟨s, 0⟩ : ℂ) ∈ ball 0 e := by
    have hEq : (⟨s, 0⟩ : ℂ) = Complex.ofReal s := rfl
    simpa only [hEq, Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs] using hlt
  have h₂ : (⟨0, s⟩ : ℂ) ∈ ball 0 e := by
    have hEq : (⟨0, s⟩ : ℂ) = (s : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    simpa only [hEq, Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hs] using hlt
  obtain ⟨x, hx, hx'⟩ := hsub h₁
  obtain ⟨y, hy, hy'⟩ := hsub h₂
  exact ⟨s, hs, x, hx, y, hy, hx', hy'⟩

/-- Two actual hyperbolic isometries agreeing on a nonempty open set
agree everywhere, including for the original orientation-reversing action. -/
theorem hyperbolic_isometry_ext_of_eqOn_open (f g : ℍ → ℍ)
    (hf : Isometry f) (hg : Isometry g) {U : Set ℍ} (hU : IsOpen U) (hne : U.Nonempty)
    (he : EqOn f g U) : f = g := by
  obtain ⟨z, hz⟩ := hne
  let P := UpperHalfPlane.toSL2R z
  let Q := UpperHalfPlane.toSL2R (g z)
  let A (x : ℍ) := P • x
  let B (x : ℍ) := Q⁻¹ • x
  have hA : Isometry A := isometry_smul ℍ P
  have hB : Isometry B := isometry_smul ℍ Q⁻¹
  have hAI : A UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
  have hBg : B (g z) = UpperHalfPlane.I := by
    change Q⁻¹ • g z = _
    rw [← UpperHalfPlane.toSL2R_smul_I (g z), inv_smul_smul]
  have hBf : B (f z) = UpperHalfPlane.I := by rw [he hz, hBg]
  have hO : UpperHalfPlane.I ∈ A ⁻¹' U := by simpa only [mem_preimage, hAI] using hz
  obtain ⟨s, hs, x, hx, y, hy, hX, hY⟩ :=
    exists_klein_test_axes _ (hU.preimage hA.continuous) hO
  have hX' : B (f (A x)) = B (g (A x)) := congrArg B (he hx)
  have hY' : B (f (A y)) = B (g (A y)) := congrArg B (he hy)
  have hF (w : ℍ) : dist (B (f (A w))) UpperHalfPlane.I =
      dist w UpperHalfPlane.I := by
    have hI' : B (f (A UpperHalfPlane.I)) = UpperHalfPlane.I := by rw [hAI, hBf]
    calc
      _ = dist (B (f (A w))) (B (f (A UpperHalfPlane.I))) := by rw [hI']
      _ = _ := by rw [hB.dist_eq, hf.dist_eq, hA.dist_eq]
  have hG (w : ℍ) : dist (B (g (A w))) UpperHalfPlane.I =
      dist w UpperHalfPlane.I := by
    have hI' : B (g (A UpperHalfPlane.I)) = UpperHalfPlane.I := by rw [hAI, hBg]
    calc
      _ = dist (B (g (A w))) (B (g (A UpperHalfPlane.I))) := by rw [hI']
      _ = _ := by rw [hB.dist_eq, hg.dist_eq, hA.dist_eq]
  -- Pull back by one global image frame. An isometry need not be supplied
  -- with a global inverse, so use the two transformed test vectors.
  let u := klein (B (g (A x)))
  let v := klein (B (g (A y)))
  have hu : kleinDot u u = s ^ 2 := by
    have h := kleinDot_eq_of_dist (hG x) (hG x) (by simp)
    rw [hX] at h
    simpa [u, kleinDot, pow_two] using h
  have hv : kleinDot v v = s ^ 2 := by
    have h := kleinDot_eq_of_dist (hG y) (hG y) (by simp)
    rw [hY] at h
    simpa [v, kleinDot, pow_two] using h
  have huv : kleinDot u v = 0 := by
    have h := kleinDot_eq_of_dist (hG x) (hG y) (by
      rw [hB.dist_eq, hg.dist_eq, hA.dist_eq])
    rw [hX, hY] at h
    simpa [u, v, kleinDot] using h
  have hdet : u.re * v.im - u.im * v.re ≠ 0 := by
    have h : (u.re * v.im - u.im * v.re) ^ 2 =
        kleinDot u u * kleinDot v v - kleinDot u v ^ 2 := by
      unfold kleinDot
      ring
    rw [hu, hv, huv] at h
    intro hzero
    rw [hzero] at h
    nlinarith only [h, sq_pos_of_pos hs]
  funext q
  let w := P⁻¹ • q
  have hw : A w = q := smul_inv_smul P q
  let F := klein (B (f (A w)))
  let G := klein (B (g (A w)))
  have h₁ : kleinDot F u = kleinDot G u := by
    have h := kleinDot_eq_of_dist ((hF w).trans (hG w).symm) ((hF x).trans (hG x).symm)
      (by simp only [hB.dist_eq, hf.dist_eq, hg.dist_eq])
    rw [hX'] at h
    exact h
  have h₂ : kleinDot F v = kleinDot G v := by
    have h := kleinDot_eq_of_dist ((hF w).trans (hG w).symm) ((hF y).trans (hG y).symm)
      (by simp only [hB.dist_eq, hf.dist_eq, hg.dist_eq])
    rw [hY'] at h
    exact h
  have hEq : F = G := by
    apply Complex.ext
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.re * v.im - u.im * v.re) * (F.re - G.re) = 0 by
        dsimp only [kleinDot] at h₁ h₂
        linear_combination v.im * h₁ - u.im * h₂)).resolve_left hdet
    · apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (u.re * v.im - u.im * v.re) * (F.im - G.im) = 0 by
        dsimp only [kleinDot] at h₁ h₂
        linear_combination u.re * h₂ - v.re * h₁)).resolve_left hdet
  have h := hB.injective (klein_injective hEq)
  rwa [hw] at h

/-- The germ of any actual metric isometry fixing the hyperbolic origin
extends to a global hyperbolic isometry. Orthogonal Klein-coordinate data
determine the extension on the entire disc. -/
private theorem centered_isometry_extends {U : Set ℍ} (hU : IsOpen U)
    (hI : UpperHalfPlane.I ∈ U) (f : U → ℍ) (hf : Isometry f)
    (hfI : f ⟨UpperHalfPlane.I, hI⟩ = UpperHalfPlane.I) :
    ∃ E : ℍ ≃ᵢ ℍ, ∀ x : U, E x.val = f x := by
  obtain ⟨s, hs, x, hx, y, hy, hX, hY⟩ := exists_klein_test_axes U hU hI
  have hRad (p : U) : dist (f p) UpperHalfPlane.I = dist p.val UpperHalfPlane.I := by
    have h := hf.dist_eq p ⟨UpperHalfPlane.I, hI⟩
    change dist (f p) (f ⟨UpperHalfPlane.I, hI⟩) = dist p.val UpperHalfPlane.I at h
    rwa [hfI] at h
  have hDp (p q : U) : kleinDot (klein (f p)) (klein (f q)) =
      kleinDot (klein p.val) (klein q.val) :=
    kleinDot_eq_of_dist (hRad p) (hRad q) (hf.dist_eq p q)
  let a := klein (f ⟨x, hx⟩)
  let b := klein (f ⟨y, hy⟩)
  have ha : kleinDot a a = s ^ 2 := by
    have h := hDp ⟨x, hx⟩ ⟨x, hx⟩
    change kleinDot a a = kleinDot (klein x) (klein x) at h
    rw [hX] at h
    simpa [kleinDot, pow_two] using h
  have hb : kleinDot b b = s ^ 2 := by
    have h := hDp ⟨y, hy⟩ ⟨y, hy⟩
    change kleinDot b b = kleinDot (klein y) (klein y) at h
    rw [hY] at h
    simpa [kleinDot, pow_two] using h
  have hab : kleinDot a b = 0 := by
    have h := hDp ⟨x, hx⟩ ⟨y, hy⟩
    change kleinDot a b = kleinDot (klein x) (klein y) at h
    rw [hX, hY] at h
    simpa [kleinDot] using h
  let u : ℂ := ⟨a.re / s, a.im / s⟩
  let v : ℂ := ⟨b.re / s, b.im / s⟩
  have hu : kleinDot u u = 1 := by
    change a.re / s * (a.re / s) + a.im / s * (a.im / s) = 1
    field_simp [hs.ne']
    simpa only [kleinDot, pow_two] using ha
  have hv : kleinDot v v = 1 := by
    change b.re / s * (b.re / s) + b.im / s * (b.im / s) = 1
    field_simp [hs.ne']
    simpa only [kleinDot, pow_two] using hb
  have huv : kleinDot u v = 0 := by
    change a.re / s * (b.re / s) + a.im / s * (b.im / s) = 0
    field_simp [hs.ne']
    simpa only [mul_zero, kleinDot] using hab
  let T (w : ℂ) : ℂ := ⟨w.re * u.re + w.im * v.re, w.re * u.im + w.im * v.im⟩
  let S (w : ℂ) : ℂ := ⟨kleinDot u w, kleinDot v w⟩
  have hTdot (w w' : ℂ) : kleinDot (T w) (T w') = kleinDot w w' := by
    dsimp [kleinDot, T] at hu hv huv ⊢
    linear_combination (w.re * w'.re) * hu + (w.im * w'.im) * hv +
      (w.re * w'.im + w.im * w'.re) * huv
  have hSleft (w : ℂ) : S (T w) = w := by
    apply Complex.ext
    · change kleinDot u (T w) = w.re
      dsimp [kleinDot, T] at hu huv ⊢
      linear_combination w.re * hu + w.im * huv
    · change kleinDot v (T w) = w.im
      dsimp [kleinDot, T] at hv huv ⊢
      linear_combination w.re * huv + w.im * hv
  have hS_inj : Function.Injective S := by
    have hd : u.re * v.im - u.im * v.re ≠ 0 := by
      have he : (u.re * v.im - u.im * v.re) ^ 2 =
          kleinDot u u * kleinDot v v - kleinDot u v ^ 2 := by
        dsimp only [kleinDot]
        ring
      rw [hu, hv, huv] at he
      intro h
      norm_num [h] at he
    intro q r h
    have hre : kleinDot u q = kleinDot u r := congrArg Complex.re h
    have him : kleinDot v q = kleinDot v r := congrArg Complex.im h
    dsimp only [kleinDot] at hre him
    apply Complex.ext
    · apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (u.re * v.im - u.im * v.re) * (q.re - r.re) = 0 by
        linear_combination v.im * hre - u.im * him)).resolve_left hd
    · apply sub_eq_zero.mp
      exact (mul_eq_zero.mp (show (u.re * v.im - u.im * v.re) * (q.im - r.im) = 0 by
        linear_combination u.re * him - v.re * hre)).resolve_left hd
  have hTright (w : ℂ) : T (S w) = w := hS_inj (hSleft (S w))
  have hTnorm (w : ℂ) : ‖T w‖ = ‖w‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simpa only [← Complex.normSq_eq_norm_sq, kleinDot_eq_normSq] using hTdot w w
  have hSnorm (w : ℂ) : ‖S w‖ = ‖w‖ := (hTnorm (S w)).symm.trans (congrArg norm (hTright w))
  let D : ball (0 : ℂ) 1 ≃ ball (0 : ℂ) 1 :=
    { toFun := fun w => ⟨T w.val, by
        simpa only [Metric.mem_ball, dist_zero_right, hTnorm] using w.property⟩
      invFun := fun w => ⟨S w.val, by
        simpa only [Metric.mem_ball, dist_zero_right, hSnorm] using w.property⟩
      left_inv := fun w => Subtype.ext (hSleft w.val)
      right_inv := fun w => Subtype.ext (hTright w.val) }
  let H := (kleinHomeomorph.toEquiv.trans D).trans kleinHomeomorph.symm.toEquiv
  have hK (w : ℍ) : klein (H w) = T (klein w) :=
    congrArg Subtype.val (kleinHomeomorph.apply_symm_apply (D (kleinHomeomorph w)))
  have hH (w : ℍ) : kleinHeight (H w) = kleinHeight w := by
    apply kleinHeight_eq_of_normSq
    rw [hK, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hTnorm]
  refine ⟨⟨H, Isometry.of_dist_eq fun p q => ?_⟩, fun p => ?_⟩
  · apply Real.cosh_injOn (dist_nonneg (x := H p) (y := H q)) (dist_nonneg (x := p) (y := q))
    rw [cosh_dist_klein, cosh_dist_klein, hH, hH, hK, hK, hTdot]
  · change H p.val = f p
    apply klein_injective
    rw [hK]
    apply hS_inj
    rw [hSleft]
    apply Complex.ext
    · have he := hDp ⟨x, hx⟩ p
      rw [hX] at he
      change (klein p.val).re = kleinDot u (klein (f p))
      change kleinDot a (klein (f p)) = kleinDot ⟨s, 0⟩ (klein p.val) at he
      simp only [kleinDot, u] at he ⊢
      field_simp [hs.ne']
      simpa only [zero_mul, add_zero, mul_comm s] using he.symm
    · have he := hDp ⟨y, hy⟩ p
      rw [hY] at he
      change (klein p.val).im = kleinDot v (klein (f p))
      change kleinDot b (klein (f p)) = kleinDot ⟨0, s⟩ (klein p.val) at he
      simp only [kleinDot, v] at he ⊢
      field_simp [hs.ne']
      simpa only [zero_mul, zero_add, mul_comm s] using he.symm

private def frameIsometry (P : SL(2, ℝ)) : ℍ ≃ᵢ ℍ :=
  ⟨{ toFun := fun x => P • x
     invFun := fun x => P⁻¹ • x
     left_inv := inv_smul_smul P
     right_inv := smul_inv_smul P }, isometry_smul ℍ P⟩

/-- A metric isometry from any open upstairs sheet extends to an actual
isometry of the whole hyperbolic plane. -/
theorem hyperbolic_isometry_extends_open {U : Set ℍ} (hU : IsOpen U) (f : U → ℍ)
    (hf : Isometry f) : ∃ E : ℍ ≃ᵢ ℍ, ∀ x : U, E x.val = f x := by
  by_cases hu : U.Nonempty
  · obtain ⟨z, hz⟩ := hu
    let P := UpperHalfPlane.toSL2R z
    let Q := UpperHalfPlane.toSL2R (f ⟨z, hz⟩)
    let A := frameIsometry P
    let B := frameIsometry Q⁻¹
    let V := A ⁻¹' U
    have hAI : A UpperHalfPlane.I = z := UpperHalfPlane.toSL2R_smul_I z
    have hBf : B (f ⟨z, hz⟩) = UpperHalfPlane.I := by
      change Q⁻¹ • f ⟨z, hz⟩ = _
      rw [← UpperHalfPlane.toSL2R_smul_I (f ⟨z, hz⟩), inv_smul_smul]
    have hI : UpperHalfPlane.I ∈ V := by simpa only [V, mem_preimage, hAI] using hz
    let g (x : V) := B (f ⟨A x.val, x.property⟩)
    have hg : Isometry g := B.isometry.comp (hf.comp (by
      apply Isometry.of_dist_eq
      intro x y
      exact A.dist_eq x.val y.val))
    have hgI : g ⟨UpperHalfPlane.I, hI⟩ = UpperHalfPlane.I := by
      have he : (⟨A UpperHalfPlane.I, hI⟩ : U) = ⟨z, hz⟩ := Subtype.ext hAI
      change B (f ⟨A UpperHalfPlane.I, hI⟩) = _
      rwa [he]
    obtain ⟨E, hE⟩ := centered_isometry_extends (hU.preimage A.continuous) hI g hg hgI
    refine ⟨(A.symm.trans E).trans B.symm, fun x => ?_⟩
    have hx : A.symm x.val ∈ V := by simpa only [V, mem_preimage, IsometryEquiv.apply_symm_apply]
      using x.property
    have h := hE ⟨A.symm x.val, hx⟩
    have hv : (⟨A (A.symm x.val), hx⟩ : U) = x := Subtype.ext (A.apply_symm_apply _)
    change E (A.symm x.val) = B (f ⟨A (A.symm x.val), hx⟩) at h
    change B.symm (E (A.symm x.val)) = f x
    rw [h, hv, B.symm_apply_apply]
  · refine ⟨IsometryEquiv.refl ℍ, fun x => (hu ⟨x.val, x.property⟩).elim⟩

private theorem klein_verticalReflection (z : ℍ) :
    klein (UpperHalfPlane.J • z) = ⟨-(klein z).re, (klein z).im⟩ := by
  have hRe : (UpperHalfPlane.J • z).re = -z.re := by
    change ((UpperHalfPlane.J • z : ℍ) : ℂ).re = _
    simp only [UpperHalfPlane.coe_J_smul, Complex.neg_re, Complex.conj_re, UpperHalfPlane.coe_re]
  have hIm : (UpperHalfPlane.J • z).im = z.im := by
    change ((UpperHalfPlane.J • z : ℍ) : ℂ).im = _
    simp only [UpperHalfPlane.coe_J_smul, Complex.neg_im, Complex.conj_im, neg_neg,
      UpperHalfPlane.coe_im]
  apply Complex.ext
  · change (2 * (UpperHalfPlane.J • z).re) / kleinDenom (UpperHalfPlane.J • z) =
      -(2 * z.re / kleinDenom z)
    simp only [kleinDenom, hRe, hIm, even_two.neg_pow, mul_neg, neg_div]
  · simp only [klein, kleinDenom, hRe, hIm, even_two.neg_pow]

private theorem verticalReflection_fixes (z : ℍ) (h : z.re = 0) :
    UpperHalfPlane.J • z = z := by
  apply klein_injective
  rw [klein_verticalReflection]
  have hK : (klein z).re = 0 := by simp [klein, h]
  apply Complex.ext
  · simp only [hK, neg_zero]
  · rfl

/-- The stabilizer of the origin and one other point on the true vertical
axis consists of the identity and the vertical reflection. -/
theorem hyperbolic_isometry_fixing_vertical_pair (f : ℍ → ℍ) (hf : Isometry f)
    (hI : f UpperHalfPlane.I = UpperHalfPlane.I) (z : ℍ) (hz : z.re = 0)
    (hzI : z ≠ UpperHalfPlane.I) (hfz : f z = z) :
    (∀ w, f w = w) ∨ (∀ w, f w = UpperHalfPlane.J • w) := by
  have hZre : (klein z).re = 0 := by simp [klein, hz]
  have hZim : (klein z).im ≠ 0 := by
    intro h
    apply hzI
    apply (klein_eq_zero z).mp
    exact Complex.ext hZre h
  have hDot (g : ℍ → ℍ) (hg : Isometry g) (hgI : g UpperHalfPlane.I = UpperHalfPlane.I)
      (u v : ℍ) : kleinDot (klein (g u)) (klein (g v)) = kleinDot (klein u) (klein v) := by
    have hRad (w : ℍ) : dist (g w) UpperHalfPlane.I = dist w UpperHalfPlane.I := by
      simpa only [hgI] using hg.dist_eq w UpperHalfPlane.I
    exact kleinDot_eq_of_dist (hRad u) (hRad v) (hg.dist_eq u v)
  have hSameIm (g : ℍ → ℍ) (hg : Isometry g) (hgI : g UpperHalfPlane.I = UpperHalfPlane.I)
      (hgz : g z = z) (w : ℍ) : (klein (g w)).im = (klein w).im := by
    have h := hDot g hg hgI w z
    rw [hgz] at h
    simp only [kleinDot, hZre, mul_zero, zero_add] at h
    exact mul_right_cancel₀ hZim h
  obtain ⟨s, hs, x, _, _, _, hX, _⟩ := exists_klein_test_axes univ isOpen_univ (mem_univ _)
  have hTest (g : ℍ → ℍ) (hg : Isometry g) (hgI : g UpperHalfPlane.I = UpperHalfPlane.I)
      (hgz : g z = z) (hgx : g x = x) : ∀ w, g w = w := by
    intro w
    apply klein_injective
    apply Complex.ext
    · have h := hDot g hg hgI w x
      rw [hgx, hX] at h
      simp only [kleinDot, mul_zero, add_zero] at h
      exact mul_right_cancel₀ hs.ne' h
    · exact hSameIm g hg hgI hgz w
  have hIm₀ : (klein (f x)).im = 0 := by rw [hSameIm f hf hI hfz x, hX]
  have hSq : ((klein (f x)).re - s) * ((klein (f x)).re + s) = 0 := by
    have h := hDot f hf hI x x
    simp only [kleinDot, hIm₀, hX, mul_zero, add_zero] at h
    linear_combination h
  rcases mul_eq_zero.mp hSq with h | h
  · left
    apply hTest f hf hI hfz
    apply klein_injective
    rw [hX]
    exact Complex.ext (sub_eq_zero.mp h) hIm₀
  · right
    have hFX : f x = UpperHalfPlane.J • x := by
      apply klein_injective
      rw [klein_verticalReflection, hX]
      exact Complex.ext (eq_neg_of_add_eq_zero_left h) hIm₀
    let g (w : ℍ) := UpperHalfPlane.J • f w
    have hg : Isometry g :=
      WP.Geometry.HyperbolicModel.ConvexDomain.verticalReflection_isometry.comp hf
    have hgI : g UpperHalfPlane.I = UpperHalfPlane.I := by
      change UpperHalfPlane.J • f UpperHalfPlane.I = UpperHalfPlane.I
      rw [hI]
      exact verticalReflection_fixes _ UpperHalfPlane.I_re
    have hgz : g z = z := by
      change UpperHalfPlane.J • f z = z
      rw [hfz]
      exact verticalReflection_fixes _ hz
    have hgx : g x = x := by
      change UpperHalfPlane.J • f x = x
      rw [hFX, smul_smul, ← pow_two, UpperHalfPlane.J_sq, one_smul]
    intro w
    have hG := hTest g hg hgI hgz hgx w
    change UpperHalfPlane.J • f w = w at hG
    calc
      f w = UpperHalfPlane.J • (UpperHalfPlane.J • f w) := by
        rw [smul_smul, ← pow_two, UpperHalfPlane.J_sq, one_smul]
      _ = UpperHalfPlane.J • w := congrArg (fun x : ℍ => UpperHalfPlane.J • x) hG

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
