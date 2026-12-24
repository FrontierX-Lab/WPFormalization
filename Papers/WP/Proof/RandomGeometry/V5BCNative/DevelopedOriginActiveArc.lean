import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRedBoundary

/-! Between two maximal points on the same original comparison circle,
all of the intervening arc is maximal against the entire deck group. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

private def redCircleRadicand (M : SL(2,ℝ)) (x : ℝ) : ℝ :=
  (M 1 0)⁻¹ ^ 2 - (x + M 1 1 / M 1 0)^2

private theorem originCircleHeight_sq_eq (M : SL(2,ℝ)) (hc : M 1 0 ≠ 0) (x : ℝ) :
    (originCircleHeight M x)^2 = max 0 (redCircleRadicand M x) := by
  unfold originCircleHeight redCircleRadicand
  rw [div_pow,Real.sq_sqrt (le_max_left _ _),sq_abs,←max_div_div_right (sq_nonneg _)]
  have hFactor : (1 - (M 1 0*x+M 1 1)^2) / (M 1 0)^2 =
      (M 1 0)⁻¹ ^ 2 - (x + M 1 1 / M 1 0)^2 := by
    field_simp [hc]
  rw [hFactor,zero_div]

/-- The positive-height abscissas where any fixed actual deck circle
realizes the physical red frontier form an order-connected set.
All other deck translates are controlled on the whole intervening arc. -/
theorem originRedHeight_active_circle_ordConnected (Δ : Subgroup SL(2,ℝ))
    [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (p : Δ) (hp : p ∈ primitiveParabolics Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1)
    (a : Δ) :
    let M := inFrame A (a:SL(2,ℝ))
    OrdConnected {x : ℝ | 0 < originCircleHeight M x ∧
      originCircleHeight M x = originRedHeight Δ A x} := by
  intro M
  refine ⟨?_⟩
  intro l hl r hr x hx
  change 0 < originCircleHeight M l ∧ originCircleHeight M l = originRedHeight Δ A l at hl
  change 0 < originCircleHeight M r ∧ originCircleHeight M r = originRedHeight Δ A r at hr
  have hc : M 1 0 ≠ 0 := by
    intro hZero
    simpa [originCircleHeight,hZero] using hl.1
  let q := redCircleRadicand M
  have hSq (y : ℝ) : (originCircleHeight M y)^2 = max 0 (q y) :=
    originCircleHeight_sq_eq M hc y
  have hLeft : 0 < q l := by
    have h := sq_pos_of_pos hl.1
    rw [hSq,lt_max_iff] at h
    exact h.resolve_left (lt_irrefl _)
  have hRight : 0 < q r := by
    have h := sq_pos_of_pos hr.1
    rw [hSq,lt_max_iff] at h
    exact h.resolve_left (lt_irrefl _)
  have hX : 0 < q x := by
    let z := -(M 1 1 / M 1 0)
    have hQ (y : ℝ) : q y = (M 1 0)⁻¹^2 - (y-z)^2 := by
      simp [q,redCircleRadicand,z]
    rw [hQ] at hLeft hRight ⊢
    rcases le_total x z with h | h
    · have hDiff : 0 ≤ (l-z)^2-(x-z)^2 := by
        have hProd := mul_nonneg (sub_nonneg.mpr hx.1) (by linarith only [hx.1,h] : 0 ≤ 2*z-x-l)
        nlinarith only [hProd]
      linarith only [hDiff,hLeft]
    · have hDiff : 0 ≤ (r-z)^2-(x-z)^2 := by
        have hProd := mul_nonneg (sub_nonneg.mpr hx.2) (by linarith only [hx.2,h] : 0 ≤ r+x-2*z)
        nlinarith only [hProd]
      linarith only [hDiff,hRight]
  have hPositive : 0 < originCircleHeight M x := by
    have h := hSq x
    rw [max_eq_right hX.le] at h
    have hNonneg : 0 ≤ originCircleHeight M x := by unfold originCircleHeight; positivity
    by_contra! hBad
    rw [le_antisymm hBad hNonneg,zero_pow (by norm_num)] at h
    exact hX.ne' h.symm
  refine ⟨hPositive,le_antisymm (originCircleHeight_le_originRedHeight Δ A p hp hForm a x) ?_⟩
  unfold originRedHeight
  apply csSup_le (range_nonempty _)
  rintro _ ⟨b,rfl⟩
  let N := inFrame A (b:SL(2,ℝ))
  change originCircleHeight N x ≤ originCircleHeight M x
  by_cases hd : N 1 0 = 0
  · simpa [originCircleHeight,hd] using hPositive.le
  · have hEndpoint (y : ℝ) (hy : 0 < q y)
        (he : originCircleHeight M y = originRedHeight Δ A y) :
        redCircleRadicand N y ≤ q y := by
      have h := originCircleHeight_le_originRedHeight Δ A p hp hForm b y
      rw [←he] at h
      have hN : 0 ≤ originCircleHeight N y := by unfold originCircleHeight; positivity
      have hPow := (sq_le_sq₀ hN (hN.trans h)).mpr h
      rw [originCircleHeight_sq_eq N hd,hSq,max_eq_right hy.le] at hPow
      exact (le_max_right _ _).trans hPow
    have hL := hEndpoint l hLeft hl.2
    have hR := hEndpoint r hRight hr.2
    let m := 2*(M 1 1/M 1 0 - N 1 1/N 1 0)
    have hAffine (u v : ℝ) :
        (redCircleRadicand N u - q u) - (redCircleRadicand N v - q v) = m*(u-v) := by
      dsimp only [redCircleRadicand,q,m]
      ring
    have hRad : redCircleRadicand N x ≤ q x := by
      rcases le_total 0 m with h | h
      · have hMult := mul_nonpos_of_nonneg_of_nonpos h (sub_nonpos.mpr hx.2)
        rw [←hAffine] at hMult
        linarith only [hMult,hR]
      · have hMult := mul_nonpos_of_nonpos_of_nonneg h (sub_nonneg.mpr hx.1)
        rw [←hAffine] at hMult
        linarith only [hMult,hL]
    have hN : 0 ≤ originCircleHeight N x := by unfold originCircleHeight; positivity
    apply (sq_le_sq₀ hN hPositive.le).mp
    rw [originCircleHeight_sq_eq N hd,hSq,max_eq_right hX.le]
    exact max_le hX.le hRad

end WP.V5.Brownian.BC
