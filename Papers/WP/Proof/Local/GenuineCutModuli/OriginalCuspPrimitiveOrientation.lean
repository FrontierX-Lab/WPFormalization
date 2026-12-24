import Papers.WP.Proof.Local.GenuineCutModuli.ActualCuspRadialCover
import Papers.WP.Proof.Local.GenuineCutModuli.PeriodicHorocycleDirection

/-! The sign of a primitive cusp deck comparison is forced by the two
actual signed parabolic frames after lifting their genuine deep tails. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation (horizontal)

variable (Ω Λ : Subgroup SL(2, ℝ))
  [DiscreteTopology Ω] [IsCancelSMul Ω ℍ] [DiscreteTopology Λ] [IsCancelSMul Λ ℍ]
  (a : ℝ) (ha : 0 < a) (ha' : a < 1/4) (c : ParabolicCuspClass Ω)
  (b : ℝ) (hb : 0 < b) (hb' : b < 1/4) (d : ParabolicCuspClass Λ)

local notation "S" => actualClosedCuspCylinders Ω a ha ha'
local notation "T" => actualClosedCuspCylinders Λ b hb hb'
local notation "P" => cuspClassFrame Ω c
local notation "Q" => cuspClassFrame Λ d
local notation "s" => cuspClassShift Ω c
local notation "t" => cuspClassShift Λ d
local notation "α" => (cuspClassPrimitive Ω c).val
local notation "β" => (cuspClassPrimitive Λ d).val
local notation "A" => cuspCutHeight s a
local notation "B" => cuspCutHeight t b
local notation "K" => Subgroup.zpowers (β : SL(2, ℝ))
local notation "u" r:max x:max => horizontal 1 (Real.exp r) (Real.exp_pos r) x

private theorem cusp_frame_at_height (P₀ : SL(2, ℝ)) (r x : ℝ) :
    (cuspCoordinates P₀).symm (x,r) = P₀ • u r x := by
  apply (cuspCoordinates P₀).injective
  rw [Homeomorph.apply_symm_apply]
  change (x,r) = horizontalCoordinates (P₀⁻¹ • (P₀ • u r x))
  rw [inv_smul_smul]
  simp [horizontalCoordinates,horizontal,Real.log_exp]

/-- The actual oriented whole-plane lift preserves the direction of
positive primitive cusp translations, in the literal given frames. -/
theorem original_cusp_primitive_deck_orientation
    (H : OrbitSurface Ω ≃ₜ OrbitSurface Λ) (G : ℍ ≃ₜ ℍ) (M : Ω ≃* Λ)
    (hIso : IsotopicToIdentity G)
    (hG : ∀ x, OrbitSurface.projection Λ (G x) = H (OrbitSurface.projection Ω x))
    (hM : ∀ (δ : Ω) x, G (δ • x) = M δ • G x)
    (R : ℝ) (hR₀ : 0 ≤ R)
    (hR : ∀ p : (S).ends c, R ≤ ((S).chart c p).1.val →
      ∃ q : (T).ends d, q.val = H p.val ∧ ((T).chart d q).1 = ((S).chart c p).1) :
    ∃ δ : Λ, (M α = δ * β * δ⁻¹ ∧ 0 < s*t) ∨ (M α = δ * β⁻¹ * δ⁻¹ ∧ s*t < 0) := by
  obtain ⟨δ,hRadius,hPeriodic⟩ := actual_cusp_radial_lift Ω a ha ha' c Λ b hb hb' d H G hG R hR₀ hR
  let f (x : ℝ) := (cuspCoordinates P).symm (x,A+R)
  let g (x : ℝ) := (δ : SL(2, ℝ))⁻¹ • G (f x)
  let θ (x : ℝ) := (cuspCoordinates Q (g x)).1
  let Q₀ := (δ : SL(2, ℝ)) * Q
  have hCoordinate (x : ℍ) : cuspCoordinates Q₀ x = cuspCoordinates Q ((δ : SL(2, ℝ))⁻¹ • x) := by
    change horizontalCoordinates (((δ : SL(2, ℝ))*Q)⁻¹ • x) = _
    rw [mul_inv_rev,mul_smul]
    rfl
  have hfShift (x : ℝ) : f (x+s) = α • f x := by
    apply (cuspCoordinates P).injective
    change cuspCoordinates P (f (x+s)) = cuspCoordinates P ((α : SL(2, ℝ)) • f x)
    rw [cuspCoordinates_smul P α s (cuspClassFrame_form Ω c)]
    have h₀ (v : ℝ) : cuspCoordinates P (f v) = (v,A+R) := (cuspCoordinates P).apply_symm_apply _
    rw [h₀,h₀]
  have hK : K ≤ Λ := Subgroup.zpowers_le.mpr (β).property
  obtain ⟨h,hh⟩ := (OrbitSurface.projection_eq_iff K (g 0) (g s)).mp hPeriodic
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp h.property
  have hActs : (β ^ m : Λ) • g 0 = g s := by
    change ((β : SL(2, ℝ)) ^ m) • g 0 = g s
    rw [hm]
    exact hh
  have hGS : δ • g s = G (f s) := by
    change (δ : SL(2, ℝ)) • ((δ : SL(2, ℝ))⁻¹ • G (f s)) = _
    exact smul_inv_smul _ _
  have hG0 : δ • g 0 = G (f 0) := by
    change (δ : SL(2, ℝ)) • ((δ : SL(2, ℝ))⁻¹ • G (f 0)) = _
    exact smul_inv_smul _ _
  have hActor : M α * δ = δ * β ^ m := by
    apply IsCancelSMul.right_cancel _ _ (g 0)
    rw [mul_smul,mul_smul,hActs,hGS,hG0,← hM]
    exact congrArg G (by simpa only [zero_add] using (hfShift 0).symm)
  have hWord : M α = δ * β ^ m * δ⁻¹ := by
    exact (by simpa only [mul_inv_cancel_right] using congrArg (fun v : Λ => v*δ⁻¹) hActor)
  have hn : M α ≠ 1 := fun hh => (cuspClassPrimitive Ω c).property.1 (M.injective (hh.trans M.map_one.symm))
  have hp (v : Λ) (k : ℕ) (hk : 2 ≤ k) : v ^ k ≠ M α := by
    intro he
    apply (cuspClassPrimitive Ω c).property.2.2 (M.symm v) k hk
    rw [← map_pow,he,M.symm_apply_apply]
  have hmSign : m = 1 ∨ m = -1 := by
    have hPower : M α = (δ * β * δ⁻¹) ^ m := hWord.trans (map_zpow (MulAut.conj δ) β m)
    exact primitive_zpow_exponent (δ * β * δ⁻¹) (M α) hn hp m hPower
  have hm0 : m ≠ 0 := by rcases hmSign with h | h <;> simp [h]
  let w : ℝ := (m : ℝ)*t
  have hw : w ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) (cuspClassShift_ne_zero Λ d)
  have hShift (x : ℝ) : θ (x+s) = θ x + w := by
    have he : g (x+s) = (β : SL(2, ℝ))^m • g x := by
      change (δ : SL(2, ℝ))⁻¹ • G (f (x+s)) = _
      rw [hfShift,hM,hWord]
      change (δ : SL(2, ℝ))⁻¹ • (((δ * β ^ m * δ⁻¹ : Λ) : SL(2, ℝ)) • G (f x)) = _
      simp only [Subgroup.coe_mul,Subgroup.coe_inv,Subgroup.coe_zpow,mul_smul,inv_smul_smul,g]
    change (cuspCoordinates Q (g (x+s))).1 = _
    rw [he,cuspCoordinates_zpow Q β t (cuspClassFrame_form Λ d)]
  have hT (x : ℝ) : (cuspCoordinates Q (g x)).2 = B+R := hRadius x R le_rfl
  have hC : Continuous θ := (cuspCoordinates Q).continuous.fst.comp
    ((continuous_const_smul (δ : SL(2, ℝ))⁻¹).comp (G.continuous.comp
      ((cuspCoordinates P).symm.continuous.comp (continuous_id.prodMk continuous_const))))
  have hI : Injective θ := by
    intro x y he
    have he' : cuspCoordinates Q (g x) = cuspCoordinates Q (g y) :=
      Prod.ext he ((hT x).trans (hT y).symm)
    have hEq := (cuspCoordinates Q).injective he'
    have hf := (cuspCoordinates P).symm.injective
      (G.injective (smul_left_cancel ((δ : SL(2, ℝ))⁻¹) hEq))
    exact congrArg Prod.fst hf
  have hAxis (x : ℝ) : G (P • u (A+R) x) = Q₀ • u (B+R) (θ x) := by
    rw [← cusp_frame_at_height,← cusp_frame_at_height]
    apply (cuspCoordinates Q₀).injective
    rw [Homeomorph.apply_symm_apply,hCoordinate]
    exact Prod.ext rfl (hT x)
  let z := (cuspCoordinates P).symm (0,A+(R+1))
  have hz : A+R < Real.log (P⁻¹ • z).im := by
    have h := congrArg Prod.snd ((cuspCoordinates P).apply_symm_apply (0,A+(R+1)))
    change A+R < (cuspCoordinates P z).2
    rw [h]
    linarith
  have hz' : B+R < Real.log (Q₀⁻¹ • G z).im := by
    change B+R < (cuspCoordinates Q₀ (G z)).2
    rw [hCoordinate,hRadius 0 (R+1) (by linarith)]
    linarith
  have hFactor : 0 < s*w := by
    rcases lt_or_gt_of_ne (cuspClassShift_ne_zero Ω c) with hNeg | hPos
    · apply mul_pos_of_neg_of_neg hNeg
      by_contra! h
      have hwPos := h.lt_of_ne hw.symm
      have hReverse (x : ℝ) : θ (x + (-s)) = θ x - w := by
        have hVal := hShift (x + (-s))
        rw [show (x+(-s))+s = x by ring] at hVal
        linarith
      exact (actual_positive_horocycle_period_not_reversed P Q₀ G hIso (A+R) (B+R)
        (-s) w (neg_pos.mpr hNeg) hwPos θ hC hI hAxis z hz hz') hReverse
    · apply mul_pos hPos
      by_contra! h
      have hwNeg := h.lt_of_ne hw
      have hReverse (x : ℝ) : θ (x+s) = θ x - (-w) := by rw [hShift,sub_neg_eq_add]
      exact (actual_positive_horocycle_period_not_reversed P Q₀ G hIso (A+R) (B+R)
        s (-w) hPos (neg_pos.mpr hwNeg) θ hC hI hAxis z hz hz') hReverse
  refine ⟨δ,?_⟩
  rcases hmSign with h | h
  · exact Or.inl ⟨by simpa only [h,zpow_one] using hWord,by simpa [w,h] using hFactor⟩
  · apply Or.inr
    refine ⟨by simpa only [h,zpow_neg_one] using hWord,?_⟩
    have hf : 0 < -(s*t) := by simpa [w,h,mul_neg] using hFactor
    exact neg_pos.mp hf

end WP.V5.Local.MarkedReference
