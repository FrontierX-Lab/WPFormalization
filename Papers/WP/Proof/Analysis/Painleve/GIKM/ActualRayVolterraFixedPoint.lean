import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualRayVolterraOperator

/-! A REAL actual Green-tail fixed point with e2 normalization at positive real lambda infinity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.Analysis.PainleveRayActual
open Complex Set Filter Metric Matrix MeasureTheory
open PainleveKapaevActual PainleveSpectralActual PainleveSpectralParameter PainleveInfinityActual
open scoped Topology NNReal Matrix.Norms.Elementwise

lemma rayUnit_norm : ‖rayUnit‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)).mpr
    intro i
    fin_cases i <;> norm_num [rayUnit]
  · simpa [rayUnit] using norm_le_pi_norm rayUnit 1

lemma rayGreenIntegral_half_bound {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) : ‖rayGreenIntegral k x z r‖ ≤ ‖z‖ / 2 := by
  have hR := rayRadius_pos k x
  have hN : 0 ≤ 4 * rayL k x * ‖z‖ :=
    mul_nonneg (mul_nonneg (by norm_num) (rayL_nonneg k x)) (norm_nonneg _)
  calc
    _ ≤ 4 * rayL k x * ‖z‖ / Real.sqrt r := rayGreenIntegral_norm z hr
    _ ≤ 4 * rayL k x * ‖z‖ / Real.sqrt (rayRadius k x) :=
      div_le_div_of_nonneg_left hN (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hr)
    _ = (4 * rayL k x / Real.sqrt (rayRadius k x)) * ‖z‖ := by ring
    _ ≤ (1 / 2) * ‖z‖ := mul_le_mul_of_nonneg_right (rayRadius_contraction k x) (norm_nonneg z)
    _ = _ := by ring

lemma rayVolterraValue_norm {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ}
    (hr : rayRadius k x ≤ r) : ‖rayVolterraValue k x z r‖ ≤ 1 + ‖z‖ / 2 := by
  exact (norm_sub_le _ _).trans
    (add_le_add (le_of_eq rayUnit_norm) (rayGreenIntegral_half_bound z hr))

/-- Continuity/boundedness are supplied by actual theorems, not caller fields. -/
def rayVolterraOperator (k : ℤ) (x : ℂ) (z : RaySpace k x) : RaySpace k x :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun r : Ici (rayRadius k x) => rayVolterraValue k x z r)
    ((continuousOn_iff_continuous_domRestrict).mp (rayVolterraValue_continuousOn k x z))
    (1 + ‖z‖ / 2) (fun r => rayVolterraValue_norm z r.property)

lemma rayVolterraOperator_norm (k : ℤ) (x : ℂ) (z : RaySpace k x) :
    ‖rayVolterraOperator k x z‖ ≤ 1 + ‖z‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  exact rayVolterraValue_norm z r.property

lemma rayVolterraOperator_sub_norm (k : ℤ) (x : ℂ) (z w : RaySpace k x) :
    ‖rayVolterraOperator k x z - rayVolterraOperator k x w‖ ≤ ‖z - w‖ / 2 := by
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro r
  change ‖rayVolterraValue k x z r - rayVolterraValue k x w r‖ ≤ _
  rw [rayVolterraValue_sub z w r.property, norm_neg]
  exact rayGreenIntegral_half_bound (z - w) r.property

/-- The REAL complete BCF space and the actual Green operator satisfy Banach contraction. -/
theorem rayVolterraOperator_contracting (k : ℤ) (x : ℂ) :
    ContractingWith (1 / 2 : ℝ≥0) (rayVolterraOperator k x) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro z w
  simpa [dist_eq_norm, div_eq_mul_inv, mul_comm] using rayVolterraOperator_sub_norm k x z w

/-- Actual Banach construction, not a selected caller-provided infinity-normalized solution. -/
def actualRayFixedPoint (k : ℤ) (x : ℂ) : RaySpace k x :=
  ContractingWith.fixedPoint (rayVolterraOperator k x) (rayVolterraOperator_contracting k x)

lemma actualRayFixedPoint_isFixedPt (k : ℤ) (x : ℂ) :
    rayVolterraOperator k x (actualRayFixedPoint k x) = actualRayFixedPoint k x :=
  (rayVolterraOperator_contracting k x).fixedPoint_isFixedPt

lemma actualRayFixedPoint_norm (k : ℤ) (x : ℂ) : ‖actualRayFixedPoint k x‖ ≤ 2 := by
  have hb := rayVolterraOperator_norm k x (actualRayFixedPoint k x)
  rw [actualRayFixedPoint_isFixedPt] at hb
  linarith

lemma rayExtend_eq {k : ℤ} {x : ℂ} (z : RaySpace k x) {r : ℝ} (hr : rayRadius k x ≤ r) :
    rayExtend k x z r = z ⟨r, hr⟩ := by
  unfold rayExtend
  congr 1
  exact Subtype.ext (max_eq_right hr)

lemma actualRayFixedPoint_equation {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    actualRayFixedPoint k x ⟨r, hr⟩ = rayUnit -
      (∫ s : ℝ in Ioi r, rayKernel x r s *ᵥ
        (infinityR5 k x (s : ℂ) *ᵥ rayExtend k x (actualRayFixedPoint k x) s)) := by
  have he := congrArg (fun z : RaySpace k x => z ⟨r, hr⟩) (actualRayFixedPoint_isFixedPt k x)
  exact he.symm

/-- Total real view of the SAME fixed point; below R the explicit max-extension is retained. -/
def actualRayColumn (k : ℤ) (x : ℂ) (r : ℝ) : Vec2 :=
  rayExtend k x (actualRayFixedPoint k x) r

lemma actualRayColumn_tail_bound {k : ℤ} {x : ℂ} {r : ℝ} (hr : rayRadius k x ≤ r) :
    ‖actualRayColumn k x r - rayUnit‖ ≤ 8 * rayL k x / Real.sqrt r := by
  rw [actualRayColumn, rayExtend_eq _ hr, actualRayFixedPoint_equation hr]
  have he : rayUnit - rayGreenIntegral k x (actualRayFixedPoint k x) r - rayUnit =
      -rayGreenIntegral k x (actualRayFixedPoint k x) r := by abel
  change ‖rayUnit - rayGreenIntegral k x (actualRayFixedPoint k x) r - rayUnit‖ ≤ _
  rw [he, norm_neg]
  apply (rayGreenIntegral_norm (actualRayFixedPoint k x) hr).trans
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg r)
  have hL := rayL_nonneg k x
  nlinarith [actualRayFixedPoint_norm k x]

/-- The actual fixed point has the promised e2 limit, proved from its OWN true tail estimate. -/
theorem actualRayColumn_tendsto (k : ℤ) (x : ℂ) :
    Tendsto (actualRayColumn k x) atTop (𝓝 rayUnit) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _
    (Real.tendsto_sqrt_atTop.const_div_atTop (8 * rayL k x))
  filter_upwards [eventually_ge_atTop (rayRadius k x)] with r hr
  exact actualRayColumn_tail_bound hr

/-- A genuine actual same-R5 fixed point and infinity normalization, without wanted data input. -/
theorem exists_actual_ray_volterra (k : ℤ) {x : ℂ} (_hx : x ∈ actualKapaevRegularSet k) :
    ∃ z : RaySpace k x, ‖z‖ ≤ 2 ∧
      (∀ (r : ℝ) (hr : rayRadius k x ≤ r), z ⟨r, hr⟩ = rayUnit -
        (∫ s : ℝ in Ioi r, rayKernel x r s *ᵥ
          (infinityR5 k x (s : ℂ) *ᵥ rayExtend k x z s))) ∧
      Tendsto (rayExtend k x z) atTop (𝓝 rayUnit) := by
  exact ⟨actualRayFixedPoint k x, actualRayFixedPoint_norm k x,
    fun _ hr => actualRayFixedPoint_equation hr, actualRayColumn_tendsto k x⟩

end WP.Analysis.PainleveRayActual
