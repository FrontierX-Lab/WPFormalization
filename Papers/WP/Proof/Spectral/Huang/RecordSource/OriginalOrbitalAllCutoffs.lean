import Papers.WP.Proof.Spectral.Huang.RecordSource.OriginalOrbitalAssembly
import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Normalization
import Papers.WP.Proof.Geometry.ActualPrimitiveCount
import Papers.WP.Proof.Spectral.RegularizedHeatSource.CompactWpHeatMeasurable

/-! The original complete orbital statistic is integrable at every finite cutoff. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open Set MeasureTheory WP WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.CoherentLift WP.V5.Stage1.NonsimpleArea
open WP.V5.OrbitalPartition WP.V5.Spectral.SimpleOneEdge WP.Critical.PrimitivePacking
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped BigOperators ENNReal UpperHalfPlane MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G}
  (A : AmbientRealization H) (hcA : CompleteAmbient A)
  (Top : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H Top) {g n : ℕ}

set_option maxHeartbeats 0 in
-- The comparison uses the actual primitive catalogue and the WP slice bounds.
open scoped _root_.Classical in
include hcA in
private theorem original_short_card_at_ambient_area (X : G.Moduli g n (fun _ => 0)) (T : ℝ) :
    ((A.model g n X).curves.short T).card ≤
      primitiveCountBound (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) T := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let : DiscreteTopology l.group := chosenSourceLift_discrete B.surface
  let : IsCancelSMul l.group ℍ := chosenSourceLift_free B.surface
  let hb := hcA g n X
  let hFinite := source_lift_finite_area B.surface hb l
  let e := primitiveEquiv B.surface hb B.curves l
  have hSub : (B.curves.short T).map e.toEmbedding
    ⊆ ActualSurface.shortClassesOfFiniteArea l.group hFinite T := by
    intro c hc
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_map.mp hc
    apply (ActualSurface.mem_shortClassesOfFiniteArea l.group hFinite T _).mpr
    change Classes.length l.group (e γ) ≤ T
    rw [primitiveEquiv_length B.surface hb B.curves l γ]
    exact (B.curves.mem_short T γ).mp hγ
  have hE := B.euler_eq
  change B.negativeEuler + 2 = 2 * B.genus + B.cusps + B.boundaries at hE
  rw [(A.topology g n X).1, (A.topology g n X).2, A.cusped g n X, Nat.add_zero] at hE
  have hE' : (B.negativeEuler : ℝ) + 2 = 2 * (g : ℝ) + (n : ℝ) := by exact_mod_cast hE
  have hA : (OrbitSurface.area l.group univ).toReal
    ≤ 2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2) := by
    have hIso := (sourceIsometry_area B.surface hb l).measure_preimage (s := univ)
      MeasurableSet.univ
    rw [Set.preimage_univ, B.gauss_bonnet] at hIso
    rw [hIso, ENNReal.toReal_ofReal (by positivity)]
    nlinarith only [hE', Real.pi_pos]
  calc
    _ = ((B.curves.short T).map e.toEmbedding).card := (Finset.card_map _).symm
    _ ≤ _ := (Finset.card_le_card hSub).trans
      (ActualSurface.actual_short_card_bound l.group hFinite _ T hA)

set_option maxHeartbeats 0 in
-- The comparison uses the actual primitive catalogue and the WP slice bounds.
open scoped _root_.Classical in
include hcA in
private theorem nonsimple_orbital_bound_at_fixed_type (X : G.Moduli g n (fun _ => 0))
    (f : ℝ → ℝ) (T B₀ : ℝ) (hf : HuangTest f T B₀) :
    |nonsimpleOrbital (A.model g n X) f T| ≤
      (primitiveCountBound (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) T : ℝ) *
        (⌊2 * T / Real.pi⌋₊ : ℝ) * (2 * B₀) := by
  let B := A.model g n X
  let l := chosenSourceLift B.surface
  let hb := hcA g n X
  let pool := (B.curves.short T).filter (fun γ => ¬SimpleTrace B γ)
  let ub := ⌊2 * T / Real.pi⌋₊
  let V (x : ℝ) (ν : ℕ) := x * f ((ν : ℝ) * x) / Real.sinh ((ν : ℝ) * x / 2)
  have hB := hf.2.1
  have hT := hf.1
  have hBound (γ : B.curves.Primitive) (hγ : γ ∈ pool) :
      |∑ ν ∈ Finset.Icc 1 ⌊T / B.curves.length γ⌋₊, V (B.curves.length γ) ν|
        ≤ (ub : ℝ) * (2 * B₀) := by
    let x := B.curves.length γ
    let c := Finset.Icc 1 ⌊T / x⌋₊
    have hx : 0 < x := (B.curves.representative γ).period_pos
    have hns := (Finset.mem_filter.mp hγ).2
    let Q := actualSingleCurvePieceData B hb l γ hns
    have hNorm := single_curve_piece_normalization B γ Q
    have hχ : (1 : ℝ) ≤ Q.piece.model.negativeEuler := by exact_mod_cast hNorm.1
    have hxLower : Real.pi / 2 ≤ x := by
      have hp := hNorm.2.2.2.1
      dsimp [x]
      nlinarith only [hχ, hp, Real.pi_pos]
    have hCard : c.card ≤ ub := by
      dsimp [c, ub]
      rw [Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      apply Nat.floor_le_floor
      calc
        _ ≤ T / (Real.pi / 2) := div_le_div_of_nonneg_left hT (half_pos Real.pi_pos) hxLower
        _ = 2 * T / Real.pi := by ring
    have hTerm (ν : ℕ) (hν : ν ∈ c) : |V x ν| ≤ 2 * B₀ := by
      have hν₁ : (1 : ℝ) ≤ ν := by exact_mod_cast (Finset.mem_Icc.mp hν).1
      have hp : 0 < (ν : ℝ) * x / 2 := by positivity
      have hS := (Real.self_le_sinh_iff).mpr hp.le
      have hden : x / 2 ≤ Real.sinh ((ν : ℝ) * x / 2) := by nlinarith only [hν₁, hS, hx]
      have hs : 0 < Real.sinh ((ν : ℝ) * x / 2) := Real.sinh_pos_iff.mpr hp
      unfold V
      rw [abs_div, abs_mul, abs_of_pos hx, abs_of_pos hs]
      apply (div_le_iff₀ hs).mpr
      have hfBound := hf.2.2.2.2.1 ((ν : ℝ) * x)
      calc
        _ ≤ x * B₀ := mul_le_mul_of_nonneg_left hfBound hx.le
        _ = (2 * B₀) * (x / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
    calc
      _ ≤ ∑ ν ∈ c, |V x ν| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ c, (2 * B₀) := Finset.sum_le_sum hTerm
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
  change |∑ γ ∈ pool, ∑ ν ∈ Finset.Icc 1 ⌊T / B.curves.length γ⌋₊, V (B.curves.length γ) ν| ≤ _
  calc
    _ ≤ ∑ γ ∈ pool, |∑ ν ∈ Finset.Icc 1 ⌊T / B.curves.length γ⌋₊, V (B.curves.length γ) ν| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ pool, (ub : ℝ) * (2 * B₀) := Finset.sum_le_sum hBound
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Finset.card_filter_le _ _).trans
        (original_short_card_at_ambient_area A hcA X T)

open scoped _root_.Classical in
include hcA MI in
/-- The actual nonsimple orbital sum is measurable and integrable at every
finite cutoff, also at the exceptional signatures. The lower bound for
nonsimple lengths precludes any contribution from arbitrarily many short
repetitions. -/
theorem actual_nonsimple_orbital_integrable_all_cutoffs
    (hSimple : ∀ (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
      H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Measurable (fun X => nonsimpleOrbital (A.model g n X) f T) ∧
      Integrable (fun X => nonsimpleOrbital (A.model g n X) f T) (wpProbability G g n) := by
  let μ := wpProbability G g n
  let : IsFiniteMeasure μ := WP.RandomGeometry.wpProbability_isFinite G g n
  have hTotal := WP.V5.Stage1.RegularizedHeat.huang_primitive_orbital_measurable
    (H := H) (g := g) (n := n) f hf.2.2.1 T
  have hSimpleMeas := actual_original_simple_orbital_measurable Top MI (g := g) (n := n)
    f T hf.2.2.1 hf.2.2.2.2.2
  have hMeas : Measurable (fun X => nonsimpleOrbital (A.model g n X) f T) := by
    convert hTotal.sub hSimpleMeas using 1
    funext X
    rw [Pi.sub_apply, ambient_orbital_split A hSimple X f T, add_sub_cancel_left]
  let C := (primitiveCountBound (2 * Real.pi * (2 * (g : ℝ) + (n : ℝ) - 2)) T : ℝ) *
    (⌊2 * T / Real.pi⌋₊ : ℝ) * (2 * B)
  refine ⟨hMeas, Integrable.of_bound hMeas.aestronglyMeasurable C (ae_of_all μ (fun X => ?_))⟩
  rw [Real.norm_eq_abs]
  exact nonsimple_orbital_bound_at_fixed_type A hcA X f T B hf

open scoped _root_.Classical in
include hcA MI in
/-- At fixed original genus and cusp count, the full supported orbital has
finite L¹ norm at every cutoff. -/
theorem original_orbital_integrable_all_cutoffs_stable (hg : 1 ≤ g) (hst : Stable g n)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (hSimple : ∀ (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
      H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n) := by
  obtain ⟨hI, _⟩ := actual_original_simple_orbital_integral_J14_stable Top MI hg hst h11
    h20 f T B hf
  have hJ := (actual_nonsimple_orbital_integrable_all_cutoffs A hcA Top MI hSimple f T B hf).2
  exact (hI.add hJ).congr (ae_of_all _ (fun X => (ambient_orbital_split A hSimple X f T).symm))

open scoped _root_.Classical in
include hcA MI in
theorem original_orbital_integrable_all_cutoffs (hg : 3 ≤ g)
    (hSimple : ∀ (X : G.Moduli g n (fun _ => 0)) (α : H.Primitive g n X),
      H.simple α ↔ SimpleTrace (A.model g n X) (A.primitiveEquiv g n X α))
    (f : ℝ → ℝ) (T B : ℝ) (hf : HuangTest f T B) :
    Integrable (fun X => huangPrimitiveOrbital H X f T) (wpProbability G g n) := by
  have h11 : (g, n) ≠ (1, 1) := fun h => by
    have : g = 1 := congrArg Prod.fst h
    omega
  have h20 : (g, n) ≠ (2, 0) := fun h => by
    have : g = 2 := congrArg Prod.fst h
    omega
  exact original_orbital_integrable_all_cutoffs_stable A hcA Top MI
    (by omega) (by unfold Stable; omega) h11 h20 hSimple f T B hf

end WP.V5.Spectral.TypedCarrier
