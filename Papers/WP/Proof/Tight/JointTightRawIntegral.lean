import Papers.WP.Proof.Tight.JointTightRawBound
import Papers.WP.Proof.V5.ShortCurves.Proofs.TightScales.RelativeScale

/-! A joint probability upper bound for all ordinary cusp-labelled cuts with
tight child boundaries. It is independent of the existence of a weighted
transform or a tight orbit integration structure. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightRawIntegral

open Set Filter Finset MeasureTheory External TightMoments
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open WP.Critical WP.Critical.CutGraphOrbits TightSeparating TightSeparating.RawCuts
open TightConnected TightLabelledCuts WP.V5.Stage1.ShortTightScales
open scoped _root_.Topology ENNReal

variable {g n k : ℕ}

lemma sum_integrals {ι α : Type*} [MeasurableSpace α] (μ : Measure α) (s : Finset ι)
    (f : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, f i x ∂μ) ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

def contribution (D : MulticurveCutData n k) (L : ℝ) : ℝ≥0∞ :=
  ∫⁻ x : Fin k → ℝ in {x | ∀ i, 0 ≤ x i},
    cutLengthTest k L x * ENNReal.ofReal (childMass D x) * ∏ i, ENNReal.ofReal (x i)

lemma contribution_mono (D : MulticurveCutData n k) {L U : ℝ} (h : L ≤ U) :
    contribution D L ≤ contribution D U := by
  apply lintegral_mono
  intro x
  apply mul_le_mul' _ le_rfl
  apply mul_le_mul' _ le_rfl
  by_cases hx : x ∈ cutLengthBox k L
  · have hy : x ∈ cutLengthBox k U := ⟨hx.1, fun i => (hx.2 i).trans h⟩
    rw [cutLengthTest, cutLengthTest, indicator_of_mem hx, indicator_of_mem hy]
  · rw [cutLengthTest, indicator_of_notMem hx]
    exact zero_le

universe w z
variable {H : HyperbolicCurveGeometry.{0, 0, w} jointGeometry}
    (A : MulticurveTopology.{0, 0, w, z} jointGeometry H)

def total (g n k : ℕ) (L : ℝ) : ℝ≥0∞ :=
  ∑ o ∈ RawCuts.selected A g n k, contribution (A.cut o) L

def normalized (g n k : ℕ) (L : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (cuspVolume jointGeometry g n))⁻¹ * total A g n k L

theorem mono (g n k : ℕ) {L U : ℝ} (h : L ≤ U) :
    normalized A g n k L ≤ normalized A g n k U :=
  mul_le_mul' le_rfl (sum_le_sum fun _ _ => contribution_mono _ h)

lemma envelope (g n k : ℕ) (L U : ℝ) (hL : 0 ≤ L) (hU : 0 ≤ U)
    (hbound : ∀ x ∈ cutLengthBox k L,
      (∑ o ∈ RawCuts.selected A g n k, childMass (A.cut o) x) ≤ U) :
    total A g n k L ≤ ENNReal.ofReal (U * L ^ (2 * k)) := by
  classical
  let V : A.Orbit g n k → (Fin k → ℝ) → ℝ := fun o x => childMass (A.cut o) x
  let f : A.Orbit g n k → (Fin k → ℝ) → ℝ≥0∞ := fun o x =>
    cutLengthTest k L x * ENNReal.ofReal (V o x) * ∏ i, ENNReal.ofReal (x i)
  have hV (o : A.Orbit g n k) (x : Fin k → ℝ) : 0 ≤ V o x := by
    unfold V childMass
    apply prod_nonneg
    exact fun _ _ => ENNReal.toReal_nonneg
  calc
    _ ≤ ∫⁻ x : Fin k → ℝ in {x | ∀ e, 0 ≤ x e},
        ∑ o ∈ RawCuts.selected A g n k, f o x := sum_integrals _ _ f
    _ = ∫⁻ x : Fin k → ℝ in {x | ∀ e, 0 ≤ x e},
        cutLengthTest k L x * ENNReal.ofReal (∑ o ∈ RawCuts.selected A g n k, V o x) *
          ∏ e, ENNReal.ofReal (x e) := by
      apply lintegral_congr
      intro x
      dsimp only [f]
      rw [ENNReal.ofReal_sum_of_nonneg (fun o _ => hV o x), Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := cut_box_integral_envelope k L U hL hU _ hbound

theorem uniform_rate (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ g ≥ N, ∀ n : ℕ,
      normalized A g n k (L / tightScale ((n : ℝ) / (g : ℝ))) ≤
        ENNReal.ofReal (C / (g : ℝ)) := by
  by_cases hk : k = 0
  · subst k
    refine ⟨1, one_pos, 0, ?_⟩
    intro g hg n
    simp [normalized, total, selected_zero]
  obtain ⟨C, hC, N, h⟩ := TightRawBound.all A k (by omega) L
  obtain ⟨M, hV⟩ := eventually_atTop.1
    (separating_volume_positive_eventually jointTheory jointGeometry)
  refine ⟨C * L ^ (2 * k) + 1, by positivity, max (max N M) 2, ?_⟩
  intro g hg n
  have hv := hV g (by omega) n
  have hgpos : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  let d := tightScale ((n : ℝ) / (g : ℝ))
  have hd : 0 < d := tightScale_pos _ (by positivity)
  let U := C * d ^ (2 * k) / (g : ℝ)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hi := envelope A g n k (L / d) (U * cuspVolume jointGeometry g n)
    (div_nonneg hL hd.le) (mul_nonneg hU hv.le) (by
      intro x hx
      apply (div_le_iff₀ hv).mp
      rw [Geometry.cuspVolume_eq_volumeModel jointTheory jointGeometry g n
        (by unfold Stable; omega)]
      exact h g (by omega) n x hx)
  refine (mul_le_mul' le_rfl hi).trans ?_
  rw [show U * cuspVolume jointGeometry g n * (L / d) ^ (2 * k) =
      cuspVolume jointGeometry g n * (C * L ^ (2 * k) / (g : ℝ)) by
      dsimp [U]
      rw [div_pow]
      field_simp, ENNReal.ofReal_mul hv.le, ← mul_assoc,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr hv) ENNReal.ofReal_ne_top, one_mul]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    hgpos.le)

end WP.V5.GenuineChildCut.TightRawIntegral
end
