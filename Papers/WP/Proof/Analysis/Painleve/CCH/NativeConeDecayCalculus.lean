import Papers.WP.Proof.Analysis.Painleve.CCH.NativeRightConeGeometry
import Mathlib.Analysis.Complex.Liouville

/-! Genuine scaled Cauchy estimates and elementary decay calculus on every
closed right cone. Constants are allowed to depend on derivative/order/cone. -/
noncomputable section
namespace WP.Analysis.PainleveNativeAsymptotic
open Set Metric

lemma ConeAnalytic.sub {f g : ℂ → ℂ} (hf : ConeAnalytic f) (hg : ConeAnalytic g) :
    ConeAnalytic (fun z => f z - g z) := by
  intro c hc hc1
  obtain ⟨R,hR,hf⟩ := hf c hc hc1
  obtain ⟨S,hS,hg⟩ := hg c hc hc1
  exact ⟨max R S,lt_max_of_lt_left hR,fun z hz hzcone =>
    (hf z ((le_max_left _ _).trans hz) hzcone).sub
      (hg z ((le_max_right _ _).trans hz) hzcone)⟩

lemma ConeDecay.sub {m : ℕ} {f g : ℂ → ℂ} (hf : ConeDecay m f) (hg : ConeDecay m g) :
    ConeDecay m (fun z => f z - g z) := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  obtain ⟨D,S,hD,_hS,hg⟩ := hg c hc hc1
  refine ⟨C + D,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro z hz hzcone
  calc
    _ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C / ‖z‖ ^ m + D / ‖z‖ ^ m :=
      add_le_add (hf z ((le_max_left _ _).trans hz) hzcone)
        (hg z ((le_max_right _ _).trans hz) hzcone)
    _ = _ := by ring

lemma ConeDecay.add {m : ℕ} {f g : ℂ → ℂ} (hf : ConeDecay m f) (hg : ConeDecay m g) :
    ConeDecay m (fun z => f z + g z) := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  obtain ⟨D,S,hD,_hS,hg⟩ := hg c hc hc1
  refine ⟨C + D,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro z hz hzcone
  calc
    _ ≤ ‖f z‖ + ‖g z‖ := norm_add_le _ _
    _ ≤ C / ‖z‖ ^ m + D / ‖z‖ ^ m :=
      add_le_add (hf z ((le_max_left _ _).trans hz) hzcone)
        (hg z ((le_max_right _ _).trans hz) hzcone)
    _ = _ := by ring

lemma ConeDecay.weaken {m n : ℕ} {f : ℂ → ℂ} (hf : ConeDecay n f) (hmn : m ≤ n) :
    ConeDecay m f := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  refine ⟨C,max R 1,hC,lt_max_of_lt_left hR,?_⟩
  intro z hz hzcone
  have hz1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hz
  apply (hf z ((le_max_left _ _).trans hz) hzcone).trans
  exact div_le_div_of_nonneg_left hC.le (by positivity) (pow_le_pow_right₀ hz1 hmn)

lemma ConeDecay.mul {m n : ℕ} {f g : ℂ → ℂ} (hf : ConeDecay m f) (hg : ConeDecay n g) :
    ConeDecay (m + n) (fun z => f z * g z) := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  obtain ⟨D,S,hD,_hS,hg⟩ := hg c hc hc1
  refine ⟨C * D,max R S,by positivity,lt_max_of_lt_left hR,?_⟩
  intro z hz hzcone
  rw [norm_mul]
  calc
    _ ≤ (C / ‖z‖ ^ m) * (D / ‖z‖ ^ n) :=
      mul_le_mul (hf z ((le_max_left _ _).trans hz) hzcone)
        (hg z ((le_max_right _ _).trans hz) hzcone) (norm_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

lemma ConeDecay.div_id {m : ℕ} {f : ℂ → ℂ} (hf : ConeDecay m f) :
    ConeDecay (m + 1) (fun z => f z / z) := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  refine ⟨C,R,hC,hR,?_⟩
  intro z hz hzcone
  rw [norm_div]
  calc
    _ ≤ (C / ‖z‖ ^ m) / ‖z‖ :=
      div_le_div_of_nonneg_right (hf z hz hzcone) (norm_nonneg z)
    _ = _ := by rw [pow_succ]; ring

lemma ConeDecay.div_two {m : ℕ} {f : ℂ → ℂ} (hf : ConeDecay m f) :
    ConeDecay m (fun z => f z / 2) := by
  intro c hc hc1
  obtain ⟨C,R,hC,hR,hf⟩ := hf c hc hc1
  refine ⟨C / 2,R,by positivity,hR,?_⟩
  intro z hz hzcone
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  exact (div_le_div_of_nonneg_right (hf z hz hzcone) (by norm_num)).trans_eq (by ring)

/-- True Cauchy differentiation gains one power per derivative on each
smaller closed cone; no derivative decay is supplied as a hypothesis. -/
theorem ConeDecay.iteratedDeriv {m : ℕ} {f : ℂ → ℂ}
    (ha : ConeAnalytic f) (hf : ConeDecay m f) (j : ℕ) :
    ConeDecay (m + j) (iteratedDeriv j f) := by
  intro c hc hc1
  obtain ⟨R,hR,ha⟩ := ha (c / 2) (by positivity) (by linarith)
  obtain ⟨C,S,hC,hS,hf⟩ := hf (c / 2) (by positivity) (by linarith)
  let D := (j.factorial : ℝ) * (2 ^ m * C) / (c / 4) ^ j
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D,max (2 * R + 2) (2 * S + 2),hD,by positivity,?_⟩
  intro z hz hzcone
  have hzR : 2 * R + 2 ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hzS : 2 * S + 2 ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hzpos : 0 < ‖z‖ := by linarith
  have hr : 0 < (c / 4) * ‖z‖ := by positivity
  have hA : AnalyticOnNhd ℂ f (closedBall z ((c / 4) * ‖z‖)) := by
    intro w hw
    obtain ⟨hlo,_hhi,hcone⟩ := rightCone_scaledDisk hc hc1 hzcone hw
    exact ha w (by linarith) hcone
  have hB : ∀ w ∈ sphere z ((c / 4) * ‖z‖), ‖f w‖ ≤ (2 ^ m * C) / ‖z‖ ^ m := by
    intro w hw
    obtain ⟨hlo,_hhi,hcone⟩ := rightCone_scaledDisk hc hc1 hzcone
      (sphere_subset_closedBall hw)
    calc
      _ ≤ C / ‖w‖ ^ m := hf w (by linarith) hcone
      _ ≤ C / (‖z‖ / 2) ^ m := div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hlo m)
      _ = _ := by rw [div_pow]; field_simp
  have hcont : DiffContOnCl ℂ f (ball z ((c / 4) * ‖z‖)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact hA.differentiableOn
  apply (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hcont hB).trans_eq
  dsimp [D]
  rw [mul_pow, pow_add]
  field_simp

end WP.Analysis.PainleveNativeAsymptotic
