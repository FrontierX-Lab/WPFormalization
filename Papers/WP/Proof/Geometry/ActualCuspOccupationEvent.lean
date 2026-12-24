import Papers.WP.Proof.Geometry.ActualWideCuspOccupation
import Papers.WP.Proof.Geometry.ActualParabolicRoot

/-! The actual cusp-occupation event can be read from a primitive short
parabolic in the same marked local quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0

namespace WP.Geometry.HyperbolicCusps

open Set Filter MeasureTheory HyperbolicModel HyperbolicModel.Axial
open HyperbolicModel.Axial.AxisClassification WP.Geometry.HyperbolicMargulis
open scoped UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Exact geometric occupation event in terms of primitives of the actual
deck group based at a lift of the root. The circumference (b) corresponds
to displacement (2 operatorname{arsinh}(b/2)). -/
theorem actual_cusp_occupation_iff_primitive_short_displacement
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (b : ℝ) (hb : 0 < b) (x : ℍ) :
    OrbitSurface.projection Γ x ∈ ⋃ c,
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1 / b)) ↔
      ∃ γ : primitiveParabolics Γ,
        dist x ((γ.val : SL(2, ℝ)) • x) < 2 * Real.arsinh (b / 2) := by
  let e := Real.arsinh (b / 2)
  have he : 0 < e := Real.arsinh_pos_iff.mpr (by positivity)
  have hHeight : |(1 : ℝ)| / (2 * Real.sinh e) = 1 / b := by
    rw [abs_one, show Real.sinh e = b / 2 from Real.sinh_arsinh _]
    congr 1
    ring
  have hReg (c : ParabolicCuspClass Γ) :
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1 / b)) =
        cuspRegion Γ e (g c).val := by
    have hS := projection_image_cuspPeriodStrip Γ (g c).val (P c) 1 e (by norm_num) he (hFrame c)
    unfold cuspPeriodStrip at hS
    rw [hHeight, abs_one] at hS
    exact hS
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    rw [hReg c] at hc
    obtain ⟨z, hz, hproj⟩ := hc
    obtain ⟨a, ha⟩ := (OrbitSurface.projection_eq_iff Γ z x).mp hproj
    let δ : Γ := a * (g c).val * a⁻¹
    have hδ : δ ∈ primitiveParabolics Γ := by
      refine ⟨?_, ?_, primitive_conjugate a (g c).val (g c).property.2.2⟩
      · exact fun h => (g c).property.1 ((MulAut.conj a).injective (by simpa [δ, MulAut.conj_apply] using h))
      · have ht := trace_conjugate ((g c).val : SL(2, ℝ)) (a : SL(2, ℝ))
        change |Matrix.trace ((δ : SL(2, ℝ)).val)| = 2
        dsimp only [δ]
        rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ht]
        exact (g c).property.2.1
    refine ⟨⟨δ, hδ⟩, ?_⟩
    change (a : SL(2, ℝ)) • z = x at ha
    change dist x ((δ : SL(2, ℝ)) • x) < 2 * e
    rw [← ha]
    simp only [δ, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul, inv_smul_smul]
    rw [(isometry_smul ℍ (a : SL(2, ℝ))).dist_eq]
    exact hz
  · rintro ⟨γ, hγ⟩
    let c : ParabolicCuspClass Γ := Quotient.mk (parabolicCuspSetoid Γ) γ
    refine mem_iUnion.mpr ⟨c, ?_⟩
    rw [hReg c]
    have hconj := (parabolicCuspClass_eq_iff Γ γ (g c)).mp (hClass c).symm
    rw [← cuspRegion_eq_of_conjugate_or_inverse Γ e γ.val (g c).val hconj]
    exact ⟨x, hγ, rfl⟩

/-- The original strict hyperbolic-sine test for the open cusp tail, with
the same primitive deck element and the same root lift. -/
theorem actual_cusp_occupation_iff_primitive_sinh
    (g : ParabolicCuspClass Γ → primitiveParabolics Γ)
    (P : ParabolicCuspClass Γ → SL(2, ℝ))
    (hClass : ∀ c, Quotient.mk (parabolicCuspSetoid Γ) (g c) = c)
    (hFrame : ∀ c, inFrame (P c) (g c).val = unipotent 1 ∨
      inFrame (P c) (g c).val = -unipotent 1)
    (b : ℝ) (hb : 0 < b) (x : ℍ) :
    OrbitSurface.projection Γ x ∈ ⋃ c,
      OrbitSurface.projection Γ '' ((fun z : ℍ => P c • z) '' horoballStrip 1 (1 / b)) ↔
      ∃ γ : primitiveParabolics Γ,
        2 * Real.sinh (dist x ((γ.val : SL(2, ℝ)) • x) / 2) < b := by
  rw [actual_cusp_occupation_iff_primitive_short_displacement Γ g P hClass hFrame b hb x]
  apply exists_congr
  intro γ
  let d := dist x ((γ.val : SL(2, ℝ)) • x)
  change d < 2 * Real.arsinh (b / 2) ↔ 2 * Real.sinh (d / 2) < b
  calc
    _ ↔ d / 2 < Real.arsinh (b / 2) := by constructor <;> intro h <;> linarith
    _ ↔ Real.sinh (d / 2) < Real.sinh (Real.arsinh (b / 2)) := Real.sinh_lt_sinh.symm
    _ ↔ _ := by rw [Real.sinh_arsinh]; constructor <;> intro h <;> linarith

/-- A short nonidentity parabolic detects precisely the same event as
a short primitive parabolic. Primitive status need not be read from the
pointed event when transferring it to a local WP law. -/
theorem primitive_short_parabolic_iff_short_parabolic (x : ℍ) (d : ℝ) :
    (∃ γ : primitiveParabolics Γ, dist x ((γ.val : SL(2, ℝ)) • x) < d) ↔
      ∃ γ : Γ, γ ≠ 1 ∧ |Matrix.trace (γ : SL(2, ℝ)).val| = 2 ∧
        dist x ((γ : SL(2, ℝ)) • x) < d := by
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ.val, γ.property.1, γ.property.2.1, hγ⟩
  · rintro ⟨γ, hne, ht, hx⟩
    obtain ⟨A, δ, q, m, _hq, hm, hForm, hTrans, hδtrace, hPrim, hPow, _⟩ :=
      exists_actual_parabolic_cusp_frame Γ γ hne ht
    have hδne : δ ≠ 1 := by
      intro he
      exact hne (by rw [hPow, he, one_pow])
    refine ⟨⟨δ, hδne, hδtrace, hPrim⟩, ?_⟩
    let z := A⁻¹ • x
    have hz : A • z = x := smul_inv_smul A x
    have hδ : dist x ((δ : SL(2, ℝ)) • x) = dist z (q +ᵥ z) := by
      rw [← hz, hTrans, (isometry_smul ℍ A).dist_eq]
    have hγ : dist x ((γ : SL(2, ℝ)) • x) = dist z (((m : ℝ) * q) +ᵥ z) := by
      rw [← hz, hPow, Subgroup.coe_pow, ← zpow_natCast, framed_parabolic_zpow A δ q hForm,
        (isometry_smul ℍ A).dist_eq, Int.cast_natCast]
    apply lt_of_le_of_lt _ hx
    rw [hδ, hγ, horizontal_displacement, horizontal_displacement]
    have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hq : |q| ≤ |(m : ℝ) * q| := by
      have hmAbs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)
      rw [abs_mul, hmAbs]
      exact le_mul_of_one_le_left (abs_nonneg _) hmR
    apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh, Real.sinh_arsinh]
    exact div_le_div_of_nonneg_right hq (by positivity)

end WP.Geometry.HyperbolicCusps
