import Papers.WP.Proof.Geometry.CuspOpeningAxis
import Papers.WP.Proof.Geometry.CuspOpeningEnergy

/-! The original ribs, exact boundary length and local quantitative costs
of the cusp-opening construction (O.2)--(O.6). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.CuspOpening
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification

/-- The opening parameter for physical geodesic boundary length L. -/
def openingStrength (L : ℝ) : ℝ := 4 * Real.sinh (L/4)^2

theorem openingStrength_pos {L : ℝ} (hL : 0 < L) : 0 < openingStrength L :=
  mul_pos (by norm_num) (sq_pos_of_pos (Real.sinh_pos_iff.mpr (by positivity)))

theorem openingStrength_trace (L : ℝ) : 2 + openingStrength L = 2 * Real.cosh (L/2) := by
  unfold openingStrength
  rw [show L/2=2*(L/4) by ring,Real.cosh_two_mul,Real.cosh_sq]
  ring

/-- The opening generator has exactly the original prescribed physical
length in the Poincaré metric. -/
theorem openingMatrix_translationLength {L : ℝ} (hL : 0 < L) :
    translationLength (openingMatrix (openingStrength L)) = L := by
  rw [translationLength_eq_arcosh _ (openingMatrix_hyperbolic (openingStrength_pos hL)),
    openingMatrix_trace,openingStrength_trace,abs_of_pos (by positivity),
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.arcosh_cosh (by positivity)]
  ring

theorem openingStrength_bounds {L : ℝ} (hL : 0 ≤ L) (hL₁ : L ≤ 1) :
    L^2/4 ≤ openingStrength L ∧ openingStrength L ≤ (Real.cosh 1 * L)^2/4 := by
  have hx : L/4 ∈ Icc (0:ℝ) 1 := ⟨by positivity,by linarith⟩
  have hM := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.sinh) (f' := Real.cosh) (a := (0:ℝ)) (b := 1) (C := Real.cosh 1)
    (fun t _ => (Real.hasDerivAt_sinh t).hasDerivWithinAt)
    (fun t ht => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _)]
      apply (Real.cosh_le_cosh (x:=t) (y:=1)).mpr
      simpa only [abs_of_nonneg ht.1,abs_one] using ht.2.le)
    (L/4) hx
  have hS : 0 ≤ Real.sinh (L/4) := Real.sinh_nonneg_iff.mpr hx.1
  have hUp : Real.sinh (L/4) ≤ Real.cosh 1 * (L/4) := by
    simpa only [Real.sinh_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hS] using hM
  have hLo := Real.self_le_sinh_iff.mpr hx.1
  unfold openingStrength
  constructor
  · nlinarith only [(sq_le_sq₀ hx.1 hS).mpr hLo]
  · nlinarith only [(sq_le_sq₀ hS (by positivity)).mpr hUp]

/-- Lowest point of the original leaf-axis segment, where it meets the
curved rib. -/
def openingRibHeight (d : ℝ) : ℝ := 1 / (Real.sqrt d * (1+d))

theorem openingRibHeight_pos {d : ℝ} (hd : 0 < d) : 0 < openingRibHeight d := by
  unfold openingRibHeight
  positivity

theorem openingRibHeight_sq {d : ℝ} (hd : 0 < d) :
    openingRibHeight d^2 = 1 / (d*(1+d)^2) := by
  rw [openingRibHeight,div_pow,mul_pow,Real.sq_sqrt hd.le,one_pow]

/-- Exact intersection of the physical axis and the opened curved rib. -/
theorem opening_axis_curved_rib {d : ℝ} (hd : 0 < d) (z : ℍ) :
    z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ∧
      z.re^2+z.im^2 = -z.re/d ↔
      z.re = -1/(1+d) ∧ z.im = openingRibHeight d := by
  have h1d : 1+d ≠ 0 := by positivity
  rw [openingMatrix_axis_iff hd,openingAxisRadius_sq hd]
  constructor
  · rintro ⟨hAxis,hRib⟩
    have hRel : -z.re/d = z.re + 1/d := by
      nlinarith only [hAxis,hRib]
    have h := (div_eq_iff hd.ne').mp hRel
    field_simp [hd.ne'] at h
    have hx : z.re = -1/(1+d) := (eq_div_iff h1d).mpr (by nlinarith only [h])
    refine ⟨hx,?_⟩
    rw [hx] at hRib
    have hy : z.im^2 = openingRibHeight d^2 := by
      rw [openingRibHeight_sq hd]
      have hPoly : (-1/(1+d):ℝ)^2 + 1/(d*(1+d)^2) = -(-1/(1+d))/d := by
        field_simp [hd.ne', h1d]
        ring
      linarith only [hRib,hPoly]
    exact le_antisymm
      ((sq_le_sq₀ z.im_pos.le (openingRibHeight_pos hd).le).mp hy.le)
      ((sq_le_sq₀ (openingRibHeight_pos hd).le z.im_pos.le).mp hy.ge)
  · rintro ⟨hx,hy⟩
    rw [hx,hy,openingRibHeight_sq hd]
    constructor <;> field_simp [hd.ne',h1d] <;> ring

/-- At either original vertical rib the axis height is exactly d⁻¹/². -/
theorem opening_axis_vertical_rib {d : ℝ} (hd : 0 < d) (z : ℍ)
    (hx : z.re = 0 ∨ z.re = 1) :
    z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)) ↔
      z.im = 1/Real.sqrt d := by
  rw [openingMatrix_axis_iff hd, openingAxisRadius_sq hd]
  have hy0 : 0 < 1/Real.sqrt d := by positivity
  have hy2 : (1/Real.sqrt d)^2 = 1/d := by rw [div_pow,Real.sq_sqrt hd.le,one_pow]
  constructor
  · intro h
    have hsq : z.im^2 = (1/Real.sqrt d)^2 := by
      rw [hy2]
      rcases hx with hx | hx <;> rw [hx] at h <;> linarith only [h]
    exact le_antisymm
      ((sq_le_sq₀ z.im_pos.le hy0.le).mp hsq.le)
      ((sq_le_sq₀ hy0.le z.im_pos.le).mp hsq.ge)
  · intro hy
    rw [hy,hy2]
    rcases hx with hx | hx <;> rw [hx] <;> norm_num

/-- Every point of the actual cropped segment lies no lower than the
curved-rib intersection. -/
theorem opening_axis_segment_above_rib {d : ℝ} (hd : 0 < d) (z : ℍ)
    (hz : z ∈ range (hyperbolicAxis (openingMatrix d) (openingMatrix_hyperbolic hd)))
    (hx : z.re ∈ Icc (-1/(1+d)) 1) :
    openingRibHeight d ≤ z.im := by
  have h1d : 1+d ≠ 0 := by positivity
  have hX : |z.re-1/2| ≤ 1/2+1/(1+d) := by
    apply abs_le.mpr
    constructor
    · have hLower : -(1/(1+d)) ≤ z.re := by simpa only [neg_div] using hx.1
      linarith only [hLower]
    · have hp : 0 < 1/(1+d) := by positivity
      linarith only [hx.2,hp]
  have hSq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 1/2+1/(1+d))).mpr hX
  rw [sq_abs] at hSq
  have hAx := (openingMatrix_axis_iff hd z).mp hz
  rw [openingAxisRadius_sq hd] at hAx
  apply (sq_le_sq₀ (openingRibHeight_pos hd).le z.im_pos.le).mp
  have he : (1/2+1/(1+d):ℝ)^2+(openingRibHeight d)^2=1/4+1/d := by
    rw [openingRibHeight_sq hd]
    field_simp [hd.ne',h1d]
    ring
  linarith only [hSq,hAx,he]

/-- The original waist scale places the curved rib above the cutoff and
gives it a uniform regular wedge box. Both physical length scales are
recorded once for the local area and Dirichlet comparisons. -/
theorem opening_local_smallness_at_physical_length :
    ∃ ε A : ℝ, 0 < ε ∧ 0 < A ∧
      ∀ L : ℝ, 0 < L → ∀ Y : ℝ, 1 < Y → L*Y ≤ ε →
      let d := openingStrength L
      d ≤ 1 ∧ d ≤ (A*L)^2/4 ∧ d*Y ≤ 1/4 ∧ d*openingAxisRadius d ≤ 1/4 ∧
      Y < openingRibHeight d ∧ d*openingAxisRadius d ≤ A*L := by
  let A := Real.cosh 1
  let ε : ℝ := 1/(8*(A+1))
  have hA : 0 < A := Real.cosh_pos _
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε,A,hε,hA,?_⟩
  intro L hL Y hY hSmall d
  have hAε : A*ε ≤ 1/8 := by
    dsimp only [ε]
    rw [mul_one_div,div_le_iff₀ (by positivity : 0<8*(A+1))]
    ring_nf
    linarith
  have hε₁ : ε ≤ 1 := by
    dsimp only [ε]
    apply (div_le_one (by positivity : 0<8*(A+1))).mpr
    nlinarith only [hA]
  have hLε : L ≤ ε := by
    calc
      L ≤ L*Y := by nlinarith only [mul_nonneg hL.le (sub_nonneg.mpr hY.le)]
      _ ≤ ε := hSmall
  have hAY : A*(L*Y) ≤ 1/8 := (mul_le_mul_of_nonneg_left hSmall hA.le).trans hAε
  have hAL : A*L ≤ 1/8 := (mul_le_mul_of_nonneg_left hLε hA.le).trans hAε
  have hd : 0 < d := openingStrength_pos hL
  have hDUpper : d ≤ (A*L)^2/4 := (openingStrength_bounds hL.le (hLε.trans hε₁)).2
  have hD : d ≤ 1 := by
    have hAsq := (sq_le_sq₀ (mul_nonneg hA.le hL.le) (by norm_num : (0:ℝ)≤1/8)).mpr hAL
    linarith only [hDUpper,hAsq]
  have hdSqrt : Real.sqrt d ≤ A*L/2 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hd.le]
    nlinarith only [hDUpper]
  have hdSqrt₁ : Real.sqrt d ≤ 1 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    simpa only [Real.sq_sqrt hd.le,one_pow] using hD
  have hd_le_sqrt : d ≤ Real.sqrt d := by
    have h := mul_le_mul_of_nonneg_right hdSqrt₁ (Real.sqrt_nonneg d)
    simpa only [← pow_two,Real.sq_sqrt hd.le,one_mul] using h
  have hDY : d*Y ≤ 1/4 := by
    calc
      _ ≤ Real.sqrt d*Y := mul_le_mul_of_nonneg_right hd_le_sqrt (by linarith only [hY])
      _ ≤ (A*L/2)*Y := mul_le_mul_of_nonneg_right hdSqrt (by linarith only [hY])
      _ ≤ _ := by linarith only [hAY]
  have hdR : d*openingAxisRadius d ≤ A*L := by
    have hSq : (d*openingAxisRadius d)^2 = d^2/4+d := by
      rw [mul_pow,openingAxisRadius_sq hd]
      field_simp [hd.ne']
    have hDR : d*openingAxisRadius d ≤ 2*Real.sqrt d := by
      apply (sq_le_sq₀ (mul_nonneg hd.le (openingAxisRadius_pos hd).le) (by positivity)).mp
      rw [hSq,mul_pow,Real.sq_sqrt hd.le]
      nlinarith only [hd, mul_le_mul_of_nonneg_right hD hd.le]
    linarith only [hDR,hdSqrt]
  have hrib : Y < openingRibHeight d := by
    unfold openingRibHeight
    apply (lt_div_iff₀ (by positivity : 0 < Real.sqrt d*(1+d))).mpr
    have hDen : Real.sqrt d*(1+d) ≤ A*L := by
      calc
        _ ≤ Real.sqrt d*2 := mul_le_mul_of_nonneg_left (by linarith only [hD]) (Real.sqrt_nonneg _)
        _ ≤ _ := by linarith only [hdSqrt]
    calc
      _ ≤ Y*(A*L) := mul_le_mul_of_nonneg_left hDen (by linarith only [hY])
      _ < 1 := by linarith only [hAY]
  have hSmallR : d*openingAxisRadius d ≤ 1/4 := hdR.trans (hAL.trans (by norm_num))
  exact ⟨hD,hDUpper,hDY,hSmallR,hrib,hdR⟩

/-- On the original physical opening scale, the entire cut axis segment
is above the seam cutoff, and the local wedge costs have exactly the
uniform orders of (O.2). The integrals here are the local area and energy
majorants on the original wedge coordinates. -/
theorem opening_local_costs_at_physical_length :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (Y M : ℝ), 1 < Y → L*Y ≤ ε →
      let d := openingStrength L
      (∀ z : ℍ, z ∈ range (hyperbolicAxis (openingMatrix d)
        (openingMatrix_hyperbolic (openingStrength_pos hL))) →
        z.re ∈ Icc (-1/(1+d)) 1 → Y < z.im) ∧
      (∫ y in (0:ℝ)..Y, wedgeEnergyDensity d M y) ≤ C*M^2*L^2*Y ∧
      (∫ y in (0:ℝ)..openingAxisRadius d, wedgeWidth d y / y^2) ≤ C*L := by
  obtain ⟨ε,A,hε,hA,hgeom⟩ := opening_local_smallness_at_physical_length
  let C := 3*A^2+2*A
  refine ⟨ε,C,hε,by dsimp [C]; positivity,?_⟩
  intro L hL Y M hY hSmall d
  have hd : 0 < d := openingStrength_pos hL
  obtain ⟨_,hDUpper,hDY,hSmallR,hrib,hdR⟩ := hgeom L hL Y hY hSmall
  refine ⟨fun z hz hx => hrib.trans_le (opening_axis_segment_above_rib hd z hz hx),?_,?_⟩
  · calc
      _ ≤ 3*M^2*d*Y := wedgeEnergy_integral_le hd (by linarith only [hY]) hDY
      _ ≤ 3*M^2*((A*L)^2/4)*Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDUpper (by positivity)) (by linarith only [hY])
      _ = (3*A^2/4)*M^2*L^2*Y := by ring
      _ ≤ _ := by
        have hC : 3*A^2/4 ≤ C := by dsimp only [C]; nlinarith only [hA,sq_nonneg A]
        gcongr
  · calc
      _ ≤ 2*d*openingAxisRadius d := wedgeArea_integral_le hd (openingAxisRadius_pos hd).le hSmallR
      _ ≤ 2*A*L := by linarith only [hdR]
      _ ≤ C*L := by
        apply mul_le_mul_of_nonneg_right _ hL.le
        dsimp only [C]
        nlinarith only [sq_nonneg A]

end WP.V5.CuspOpening
