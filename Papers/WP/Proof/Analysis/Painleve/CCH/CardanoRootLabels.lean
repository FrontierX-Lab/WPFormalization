import Papers.WP.Proof.Analysis.Painleve.CCH.CardanoCubic

/-! Full-upper-half-plane labels from the actual Cardano branches. -/
noncomputable section
namespace WP.Analysis.PainleveCardano
open Complex

def cardanoTheta (s : ℂ) : ℝ := arg (cardanoQ s) / 3
def cardanoExponent (k : Fin 3) (s : ℂ) : ℂ :=
  log (cardanoQ s) / 3 + (2 * Real.pi * I / 3) * k.val

lemma cardanoTheta_bounds {s : ℂ} (hs : s ∈ upperParameterDomain) :
    -Real.pi / 3 < cardanoTheta s ∧ cardanoTheta s < 0 := by
  have hl := neg_pi_lt_arg (cardanoQ s)
  have hu := arg_neg_iff.mpr (cardanoQ_im hs)
  dsimp only [cardanoTheta]
  constructor <;> linarith

lemma cardanoZ_arg {s : ℂ} (hs : s ∈ upperParameterDomain) :
    arg (cardanoZ s) = cardanoTheta s := by
  rw [cardanoZ, arg_exp]
  have hb := cardanoTheta_bounds hs
  have he : (log (cardanoQ s) / 3).im = cardanoTheta s := by
    simp [cardanoTheta, Complex.log_im]
  rw [he]
  apply (toIocMod_eq_self Real.two_pi_pos).mpr
  constructor <;> linarith [Real.pi_pos]

lemma cardanoW_exp (k : Fin 3) (s : ℂ) :
    cardanoW k s = exp (cardanoExponent k s) := by
  rw [cardanoW, cardanoOmega, cardanoZ, ← exp_nat_mul, ← exp_add]
  congr 1
  dsimp only [cardanoExponent]
  ring

lemma cardanoExponent_re (k : Fin 3) (s : ℂ) :
    (cardanoExponent k s).re = (log (cardanoQ s) / 3).re := by
  norm_num [cardanoExponent, mul_re, mul_im]

lemma cardanoExponent_im (k : Fin 3) (s : ℂ) :
    (cardanoExponent k s).im = cardanoTheta s + 2 * Real.pi * k.val / 3 := by
  norm_num [cardanoExponent, cardanoTheta, mul_re, mul_im, Complex.log_im]
  ring

lemma exp_jet_re (b : ℂ) :
    (-1 + exp b + (exp b)⁻¹).re =
      -1 + (Real.exp b.re + (Real.exp b.re)⁻¹) * Real.cos b.im := by
  rw [← exp_neg]
  simp [exp_re, Real.exp_neg]
  ring

lemma exp_jet_im (b : ℂ) :
    (-1 + exp b + (exp b)⁻¹).im =
      (Real.exp b.re - (Real.exp b.re)⁻¹) * Real.sin b.im := by
  rw [← exp_neg]
  simp [exp_im, Real.exp_neg]
  ring

lemma cardanoRoot_re (k : Fin 3) (s : ℂ) :
    (cardanoRoot k s).re = -1 + (‖cardanoZ s‖ + ‖cardanoZ s‖⁻¹) *
      Real.cos (cardanoTheta s + 2 * Real.pi * k.val / 3) := by
  rw [cardanoRoot, cardanoW_exp, exp_jet_re, cardanoExponent_re,
    cardanoExponent_im]
  rw [cardanoZ, norm_exp]

lemma cardanoRoot_im (k : Fin 3) (s : ℂ) :
    (cardanoRoot k s).im = (‖cardanoZ s‖ - ‖cardanoZ s‖⁻¹) *
      Real.sin (cardanoTheta s + 2 * Real.pi * k.val / 3) := by
  rw [cardanoRoot, cardanoW_exp, exp_jet_im, cardanoExponent_re,
    cardanoExponent_im]
  rw [cardanoZ, norm_exp]

lemma cardano_radial_bounds {s : ℂ} (hs : s ∈ upperParameterDomain) :
    2 < ‖cardanoZ s‖ + ‖cardanoZ s‖⁻¹ ∧
      0 < ‖cardanoZ s‖ - ‖cardanoZ s‖⁻¹ := by
  have hr := cardanoZ_norm_gt_one hs
  have hp : 0 < ‖cardanoZ s‖ := by linarith
  have hi := inv_pos.mpr hp
  have hm := mul_inv_cancel₀ hp.ne'
  have his : ‖cardanoZ s‖⁻¹ < 1 := (inv_lt_one₀ hp).mpr hr
  constructor
  · have hsq : 0 < (‖cardanoZ s‖ - 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  · linarith

/-- Original r3 region, derived without a root-location premise. -/
lemma cardanoRoot_zero_location {s : ℂ} (hs : s ∈ upperParameterDomain) :
    0 < (cardanoRoot 0 s).re ∧ (cardanoRoot 0 s).im < 0 := by
  obtain ⟨htl, htu⟩ := cardanoTheta_bounds hs
  obtain ⟨hR, hD⟩ := cardano_radial_bounds hs
  have hc : 1 / 2 < Real.cos (cardanoTheta s) := by
    have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith : 0 ≤ -cardanoTheta s)
      (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) (by linarith :
        -cardanoTheta s < Real.pi / 3)
    simpa [Real.cos_pi_div_three] using hh
  have hn := Real.sin_neg_of_neg_of_neg_pi_lt htu (by linarith [Real.pi_pos])
  rw [cardanoRoot_re, cardanoRoot_im]
  norm_num
  constructor
  · nlinarith
  · exact mul_neg_of_pos_of_neg hD hn

/-- Original r2 region. -/
lemma cardanoRoot_one_location {s : ℂ} (hs : s ∈ upperParameterDomain) :
    0 < (cardanoRoot 1 s).im := by
  obtain ⟨htl, htu⟩ := cardanoTheta_bounds hs
  have hD := (cardano_radial_bounds hs).2
  rw [cardanoRoot_im]
  norm_num
  apply mul_pos hD
  apply Real.sin_pos_of_pos_of_lt_pi <;> linarith [Real.pi_pos]

/-- The k=2 angle is reduced by 2π before sign estimates. -/
lemma cardanoRoot_two_location {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (cardanoRoot 2 s).re < -2 ∧ (cardanoRoot 2 s).im < 0 := by
  obtain ⟨htl, htu⟩ := cardanoTheta_bounds hs
  obtain ⟨hR, hD⟩ := cardano_radial_bounds hs
  let phi := cardanoTheta s - 2 * Real.pi / 3
  have hp : -Real.pi < phi ∧ phi < -(2 * Real.pi / 3) := by
    dsimp only [phi]
    constructor <;> linarith
  have hcos : Real.cos phi < -(1 / 2) := by
    have hc := Real.cos_lt_cos_of_nonneg_of_le_pi
      (by linarith [Real.pi_pos] : 0 ≤ 2 * Real.pi / 3)
      (by linarith : -phi ≤ Real.pi) (by linarith : 2 * Real.pi / 3 < -phi)
    have he : Real.cos (2 * Real.pi / 3) = -(1 / 2) := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    simpa [he] using hc
  have hsin : Real.sin phi < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [Real.pi_pos]) hp.1
  have he : cardanoTheta s + 2 * Real.pi * (2 : Fin 3).val / 3 =
      phi + 2 * Real.pi := by norm_num; dsimp only [phi]; ring
  rw [cardanoRoot_re, cardanoRoot_im, he, Real.cos_add_two_pi, Real.sin_add_two_pi]
  constructor
  · nlinarith
  · exact mul_neg_of_pos_of_neg hD hsin

/-- The geometric labels are actual functions, not archived unidentified roots. -/
def nativeRoot1 : ℂ → ℂ := cardanoRoot 2
def nativeRoot2 : ℂ → ℂ := cardanoRoot 1
def nativeRoot3 : ℂ → ℂ := cardanoRoot 0

lemma nativeRoots_locations {s : ℂ} (hs : s ∈ upperParameterDomain) :
    (nativeRoot1 s).im < 0 ∧ (nativeRoot1 s).re < -2 ∧
      0 < (nativeRoot2 s).im ∧ (nativeRoot3 s).im < 0 ∧ 0 < (nativeRoot3 s).re := by
  exact ⟨(cardanoRoot_two_location hs).2, (cardanoRoot_two_location hs).1,
    cardanoRoot_one_location hs, (cardanoRoot_zero_location hs).2,
    (cardanoRoot_zero_location hs).1⟩

lemma cardanoRoots_injective {s : ℂ} (hs : s ∈ upperParameterDomain) :
    Function.Injective (fun k : Fin 3 ↦ cardanoRoot k s) := by
  obtain ⟨h0r, h0i⟩ := cardanoRoot_zero_location hs
  have h1 := cardanoRoot_one_location hs
  obtain ⟨h2r, h2i⟩ := cardanoRoot_two_location hs
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    exfalso
    have hi := congrArg Complex.im hij
    have hr := congrArg Complex.re hij
    norm_num at hi hr
    linarith

lemma nativeRoot1_analytic : AnalyticOnNhd ℂ nativeRoot1 upperParameterDomain :=
  cardanoRoot_analytic 2
lemma nativeRoot2_analytic : AnalyticOnNhd ℂ nativeRoot2 upperParameterDomain :=
  cardanoRoot_analytic 1
lemma nativeRoot3_analytic : AnalyticOnNhd ℂ nativeRoot3 upperParameterDomain :=
  cardanoRoot_analytic 0

end WP.Analysis.PainleveCardano
