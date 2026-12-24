import Papers.WP.Proof.Analysis.Painleve.GIKMFamily
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The actual GIKM family in Kapaev's y''=6y^2+x coordinate, on its true regular locus. -/
noncomputable section
namespace WP.Analysis.PainleveKapaevActual
open Complex Set Filter
open PainleveGIKMActual
open scoped Topology

/-- The literal coordinate in the target paper C.9; this is a fixed, not arbitrary, root. -/
def kapaevScale : ℂ :=
  (Real.rpow 6 (-1 / 5 : ℝ) : ℂ) * exp (I * ((Real.pi / 5 : ℝ) : ℂ))

lemma kapaevScale_fifth : kapaevScale ^ 5 = -1 / 6 := by
  have hr : (Real.rpow 6 (-1 / 5 : ℝ)) ^ 5 = 1 / 6 := by
    rw [Real.rpow_eq_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 6)]
    norm_num
  have he : exp (I * ((Real.pi / 5 : ℝ) : ℂ)) ^ 5 = -1 := by
    rw [← Complex.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    have harg : (5 : ℂ) * (I * ((Real.pi / 5 : ℝ) : ℂ)) = (Real.pi : ℂ) * I := by
      push_cast
      ring
    rw [harg, Complex.exp_pi_mul_I]
  rw [kapaevScale, mul_pow, he, ← Complex.ofReal_pow, hr]
  norm_num

lemma kapaevScale_ne_zero : kapaevScale ≠ 0 := by
  intro h
  have hh := kapaevScale_fifth
  rw [h, zero_pow (by norm_num : (5 : ℕ) ≠ 0)] at hh
  norm_num at hh

/-- This is the genuine actual family pullback, with no pole-free extension asserted. -/
def actualKapaevY (k : ℤ) (x : ℂ) : ℂ := kapaevScale ^ 2 * family k (kapaevScale * x)

/-- The domain records analyticity of the ORIGINAL actual family at the actual pullback point. -/
def actualKapaevRegularSet (k : ℤ) : Set ℂ :=
  {x | AnalyticAt ℂ (family k) (kapaevScale * x)}

lemma actualKapaevRegularSet_isOpen (k : ℤ) : IsOpen (actualKapaevRegularSet k) := by
  exact (isOpen_analyticAt ℂ (family k)).preimage (continuous_const.mul continuous_id)

/-- Every actual family member supplies a real nonempty analytic domain, via its wide sector. -/
lemma actualKapaevRegularSet_nonempty (k : ℤ) : (actualKapaevRegularSet k).Nonempty := by
  have he : 0 < Real.pi / 5 := by positivity
  have he' : Real.pi / 5 < 4 * Real.pi / 5 := by linarith [Real.pi_pos]
  obtain ⟨R, _hR, ha⟩ := family_sector_analytic k (Real.pi / 5) he he'
  let φ : ℝ := -2 * Real.pi / 5 + 4 * Real.pi * k / 5
  let z := WP.External.PainleveAnalytic.ray φ (R + 1)
  have hz : z ∈ WP.External.PainleveAnalytic.gikmSector k (Real.pi / 5) R := by
    refine ⟨R + 1, φ, by linarith, ?_, ?_, rfl⟩ <;> dsimp [φ] <;> linarith [Real.pi_pos]
  refine ⟨z / kapaevScale, ?_⟩
  change AnalyticAt ℂ (family k) (kapaevScale * (z / kapaevScale))
  rw [mul_div_cancel₀ z kapaevScale_ne_zero]
  exact ha z hz

lemma actualKapaevY_analytic_iff (k : ℤ) (x : ℂ) :
    AnalyticAt ℂ (actualKapaevY k) x ↔ x ∈ actualKapaevRegularSet k := by
  have hmul : AnalyticAt ℂ (fun x : ℂ => kapaevScale * x) x :=
    analyticAt_const.mul analyticAt_id
  constructor
  · intro ha
    have hh := ha.div analyticAt_const (pow_ne_zero 2 kapaevScale_ne_zero)
    have hcomp : AnalyticAt ℂ (fun x => family k (kapaevScale * x)) x := by
      convert hh using 1
      funext z
      dsimp [actualKapaevY]
      field_simp [kapaevScale_ne_zero]
    exact (analyticAt_comp_iff_of_deriv_ne_zero hmul (by
      simpa using kapaevScale_ne_zero)).mp hcomp
  · intro ha
    exact analyticAt_const.mul (ha.comp hmul)

lemma actualKapaevY_hasDerivAt {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    HasDerivAt (actualKapaevY k)
      (kapaevScale ^ 3 * deriv (family k) (kapaevScale * x)) x := by
  apply ((hx.differentiableAt.hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul kapaevScale)).const_mul (kapaevScale ^ 2)).congr_deriv
  ring

lemma actualKapaevY_deriv {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    deriv (actualKapaevY k) x = kapaevScale ^ 3 * deriv (family k) (kapaevScale * x) :=
  (actualKapaevY_hasDerivAt hx).deriv

lemma actualKapaevY_second_deriv {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    deriv (deriv (actualKapaevY k)) x =
      kapaevScale ^ 4 * deriv (deriv (family k)) (kapaevScale * x) := by
  have he : deriv (actualKapaevY k) =ᶠ[𝓝 x]
      (fun z => kapaevScale ^ 3 * deriv (family k) (kapaevScale * z)) := by
    filter_upwards [(actualKapaevRegularSet_isOpen k).mem_nhds hx] with z hz
    exact actualKapaevY_deriv hz
  have hd : HasDerivAt (fun z => kapaevScale ^ 3 * deriv (family k) (kapaevScale * z))
      (kapaevScale ^ 4 * deriv (deriv (family k)) (kapaevScale * x)) x := by
    apply ((hx.deriv.differentiableAt.hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul kapaevScale)).const_mul (kapaevScale ^ 3)).congr_deriv
    ring
  rw [he.deriv_eq, hd.deriv]

/-- The genuine normalization changes -6z to +x; the fifth-root sign is essential. -/
theorem actualKapaevY_ode {k : ℤ} {x : ℂ} (hx : x ∈ actualKapaevRegularSet k) :
    deriv (deriv (actualKapaevY k)) x = 6 * (actualKapaevY k x) ^ 2 + x := by
  rw [actualKapaevY_second_deriv hx, family_ode k _ hx]
  calc
    _ = 6 * (actualKapaevY k x) ^ 2 - 6 * kapaevScale ^ 5 * x := by
      dsimp [actualKapaevY]
      ring
    _ = _ := by rw [kapaevScale_fifth]; ring

end WP.Analysis.PainleveKapaevActual
