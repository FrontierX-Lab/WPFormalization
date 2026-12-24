import Papers.WP.Proof.Local.BasedCarrier.AxisGeometry
import Papers.WP.Proof.Local.T0.PSLPositiveFrame
import Papers.WP.Proof.Geometry.OrientedBoundaryReflectionLift

/-! The local opposite-side sewing map at an arbitrary prescribed positive cuff.
It uses the actual deck generators and the full metric axes of both pieces. -/

noncomputable section
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local
open WP.V5.RootedHolonomy.PositiveFrame (project project_neg)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness
open WP.Geometry.HyperbolicCollar

private theorem diagonal_commute (s t : ℝ) : Commute (diagonal s) (diagonal t) := by
  change diagonal s * diagonal t = diagonal t * diagonal s
  rw [← diagonal_add, ← diagonal_add, add_comm s t]

/-- A frame simultaneously fixes the prescribed arclength origin and the
actual deck translation. The choice of SL lift does not affect the PSL deck. -/
theorem actual_axis_frame (a : PSL2) (α : ℝ → ℍ) (hα : Isometry α)
    (L : ℝ) (hL : 0 < L) (htrans : ∀ t, a • α t = α (t + L)) :
    ∃ P : SL(2, ℝ), (∀ t, α t = P • axis t) ∧
      a = project (P * diagonal L * P⁻¹) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  change project A = a at hA
  have ht (t : ℝ) : A • α t = α (t + L) := by
    change project A • α t = α (t + L)
    rw [hA, htrans]
  have h := hyperbolic_of_positive_axis A α hα L hL ht
  obtain ⟨s, hs⟩ := axis_eq_shift A h α hα L hL ht
  let Q := conjugator A h
  let P := Q * diagonal s
  have hp : L = traceLength A :=
    (period_eq_translationLength A α hα L hL ht).trans
      (translationLength_eq_traceLength A h)
  have he : P * diagonal L * P⁻¹ = Q * diagonal (traceLength A) * Q⁻¹ := by
    rw [hp]
    dsimp only [P]
    calc
      _ = Q * (diagonal s * diagonal (traceLength A)) * (diagonal s)⁻¹ * Q⁻¹ := by group
      _ = _ := by rw [(diagonal_commute s (traceLength A)).eq]; group
  refine ⟨P, fun t => ?_, ?_⟩
  · rw [hs t]
    change Q • axis (t + s) = (Q * diagonal s) • axis t
    rw [mul_smul, diagonal_axis]
  · rw [← hA, he]
    rcases conjugator_spec A h with hform | hform
    · exact congrArg project hform
    · exact (congrArg project hform).trans (project_neg _)

/-- The actual prescribed opposite-side sewing matrix with its full real phase. -/
def oppositeSewingMotion (P Q : SL(2, ℝ)) (τ : ℝ) : PSL2 :=
  project (Q * (diagonal τ * quarterTurn) * P⁻¹)

/-- The explicit opposite-side motion for two normalized physical boundary axes. -/
theorem actual_sew_in_frames_explicit (P Q : SL(2, ℝ)) (L τ : ℝ) :
    let g := oppositeSewingMotion P Q τ;
      (∀ t, g • (P • axis t) = Q • axis (τ - t)) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) ∧
      (∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re) ∧
      (∀ k : ℤ, g * project (P * diagonal L * P⁻¹) ^ k * g⁻¹ =
        project (Q * diagonal L * Q⁻¹) ^ (-k)) := by
  let A := diagonal τ * quarterTurn
  let M := Q * A * P⁻¹
  have hM (z : ℍ) : Q⁻¹ • (M • z) = A • (P⁻¹ • z) := by
    simp only [M, mul_smul, inv_smul_smul]
  have hA : A * diagonal L * A⁻¹ = (diagonal L)⁻¹ := by
    calc
      _ = diagonal τ * (quarterTurn * diagonal L * quarterTurn⁻¹) *
          (diagonal τ)⁻¹ := by dsimp [A]; group
      _ = (diagonal L)⁻¹ := by
        rw [quarterTurn_conjugate_diagonal, (diagonal_commute τ (-L)).eq,
          ← diagonal_inv]
        group
  have hconj : project M * project (P * diagonal L * P⁻¹) * (project M)⁻¹ =
      (project (Q * diagonal L * Q⁻¹))⁻¹ := by
    simp only [← map_inv, ← map_mul]
    congr 1
    calc
      _ = Q * (A * diagonal L * A⁻¹) * Q⁻¹ := by dsimp [M]; group
      _ = _ := by rw [hA]; group
  have h0 : A 0 0 = 0 := by
    change ((diagonal τ).val * quarterTurn.val) 0 0 = 0
    simp [diagonal_val, quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]
  have h1 : A 1 1 = 0 := by
    change ((diagonal τ).val * quarterTurn.val) 1 1 = 0
    simp [diagonal_val, quarterTurn, Matrix.mul_apply, Fin.sum_univ_two]
  change (∀ t, project M • (P • axis t) = _) ∧ _ ∧ _ ∧ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    change M • (P • axis t) = Q • axis (τ - t)
    simp only [M, A, mul_smul, inv_smul_smul, quarterTurn_axis, diagonal_axis]
    rw [sub_eq_neg_add]
  · intro z
    obtain ⟨he, hp⟩ := WP.Geometry.HyperbolicModel.ConvexDomain.antidiagonal_re
      A h0 h1 (P⁻¹ • z)
    change 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (M • z)).re < 0
    rw [hM, he, div_lt_iff₀ hp, zero_mul, neg_lt_zero]
  · intro z
    obtain ⟨he, hp⟩ := WP.Geometry.HyperbolicModel.ConvexDomain.antidiagonal_re
      A h0 h1 (P⁻¹ • z)
    change (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (M • z)).re
    rw [hM, he, lt_div_iff₀ hp, zero_mul, neg_pos]
  · intro k
    change MulAut.conj (project M) (project (P * diagonal L * P⁻¹) ^ k) = _
    rw [map_zpow, MulAut.conj_apply, hconj, inv_zpow, zpow_neg]

/-- The opposite-side extension for two normalized physical boundary axes. -/
theorem actual_sew_in_frames (P Q : SL(2, ℝ)) (L τ : ℝ) :
    ∃ g : PSL2,
      (∀ t, g • (P • axis t) = Q • axis (τ - t)) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) ∧
      (∀ z : ℍ, (P⁻¹ • z).re < 0 ↔ 0 < (Q⁻¹ • (g • z)).re) ∧
      (∀ k : ℤ, g * project (P * diagonal L * P⁻¹) ^ k * g⁻¹ =
        project (Q * diagonal L * Q⁻¹) ^ (-k)) :=
  ⟨oppositeSewingMotion P Q τ, actual_sew_in_frames_explicit P Q L τ⟩

/-- With matching positive cuff periods, the prescribed shift reverses
both given arclength parameters and the actual boundary deck action. -/
theorem actual_equal_cuff_sew (a b : PSL2) (α β : ℝ → ℍ)
    (hα : Isometry α) (hβ : Isometry β) (L : ℝ) (hL : 0 < L)
    (hαt : ∀ t, a • α t = α (t + L)) (hβt : ∀ t, b • β t = β (t + L)) (τ : ℝ) :
    ∃ (P Q : SL(2, ℝ)) (g : PSL2),
      (∀ t, α t = P • axis t) ∧ (∀ t, β t = Q • axis t) ∧
      (∀ t, g • α t = β (τ - t)) ∧
      (∀ z : ℍ, 0 < (P⁻¹ • z).re ↔ (Q⁻¹ • (g • z)).re < 0) ∧
      (∀ k : ℤ, g * a ^ k * g⁻¹ = b ^ (-k)) := by
  obtain ⟨P, hP, ha⟩ := actual_axis_frame a α hα L hL hαt
  obtain ⟨Q, hQ, hb⟩ := actual_axis_frame b β hβ L hL hβt
  obtain ⟨g, ht, hs, _, hg⟩ := actual_sew_in_frames P Q L τ
  refine ⟨P, Q, g, hP, hQ, fun t => ?_, hs, fun k => ?_⟩
  · rw [hP, hQ]
    exact ht t
  · rw [ha, hb]
    exact hg k

end WP.V5.Stage1.DisjointCarriers
