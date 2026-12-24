import Papers.WP.Proof.Topology.ClosedCylinderEnds
import Papers.WP.Proof.External.PantsFamily
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Completing the literal twice-punctured closed disk along its circle
gives the original open pants model. -/

noncomputable section
set_option autoImplicit false

open Set
namespace WP.V5.Spectral.SchulzeExact

open WP.External.PantsCluster WP.V5.Local.FN WP.Topology

private abbrev PuncturedPlane :=
  {z : ℂ // z ≠ (1 / 2 : ℂ) ∧ z ≠ -(1 / 2 : ℂ)}

private def innerDisk : Set PuncturedPlane := {z | ‖z.val‖ ≤ 1}
private def outerCylinder : Set PuncturedPlane := {z | 1 ≤ ‖z.val‖}

private lemma half_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
  norm_num [norm_div, Complex.norm_natCast]

private def diskInPlane : TwicePuncturedDisk ≃ₜ innerDisk where
  toFun z := ⟨⟨z.val, z.property.2⟩, z.property.1⟩
  invFun z := ⟨z.val.val, z.property, z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma outside_punctures (z : ℂ) (hz : 1 ≤ ‖z‖) :
    z ≠ (1 / 2 : ℂ) ∧ z ≠ -(1 / 2 : ℂ) := by
  constructor <;> intro h <;> rw [h] at hz
  · rw [half_norm] at hz
    norm_num at hz
  · rw [norm_neg, half_norm] at hz
    norm_num at hz

private def outerRadiusAngle : outerCylinder ≃ₜ Ici (0 : ℝ) × Circle where
  toFun z :=
    (⟨‖z.val.val‖ - 1, by exact sub_nonneg.mpr (show 1 ≤ ‖z.val.val‖ from z.property)⟩,
      ⟨‖z.val.val‖⁻¹ • z.val.val, by
        have hz : 0 < ‖z.val.val‖ := zero_lt_one.trans_le z.property
        change ‖z.val.val‖⁻¹ • z.val.val ∈ Metric.sphere (0 : ℂ) 1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hz.le), inv_mul_cancel₀ hz.ne']⟩)
  invFun p :=
    let z := (1 + p.1.val) • (p.2 : ℂ)
    have hp : 0 ≤ p.1.val := p.1.property
    have hz : 1 ≤ ‖z‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        Circle.norm_coe, mul_one]
      linarith
    ⟨⟨z, outside_punctures z hz⟩, hz⟩
  left_inv z := by
    have hn : 0 < ‖z.val.val‖ := zero_lt_one.trans_le z.property
    apply Subtype.ext
    apply Subtype.ext
    change (1 + (‖z.val.val‖ - 1)) • (‖z.val.val‖⁻¹ • z.val.val) = z.val.val
    rw [show 1 + (‖z.val.val‖ - 1) = ‖z.val.val‖ by ring, smul_smul,
      mul_inv_cancel₀ hn.ne', one_smul]
  right_inv p := by
    have hp₀ : 0 ≤ p.1.val := p.1.property
    have hp : 0 < 1 + p.1.val := by linarith
    have hNorm : ‖(1 + p.1.val) • (p.2 : ℂ)‖ = 1 + p.1.val := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp, Circle.norm_coe, mul_one]
    apply Prod.ext
    · apply Subtype.ext
      change ‖(1 + p.1.val) • (p.2 : ℂ)‖ - 1 = p.1.val
      rw [hNorm]
      ring
    · apply Subtype.ext
      change ‖(1 + p.1.val) • (p.2 : ℂ)‖⁻¹ • ((1 + p.1.val) • (p.2 : ℂ)) = p.2.val
      rw [hNorm, smul_smul, inv_mul_cancel₀ hp.ne', one_smul]
  continuous_toFun := by
    have hz : Continuous (fun z : outerCylinder => z.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    have hN : Continuous (fun z : outerCylinder => ‖z.val.val‖) := hz.norm
    exact ((hN.sub continuous_const).subtype_mk _).prodMk
      (((hN.inv₀ fun z => (zero_lt_one.trans_le z.property).ne').smul hz).subtype_mk _)
  continuous_invFun := by
    have hR : Continuous (fun p : Ici (0 : ℝ) × Circle => p.1.val) :=
      continuous_subtype_val.comp continuous_fst
    have hZ : Continuous (fun p : Ici (0 : ℝ) × Circle => (1 + p.1.val) • (p.2 : ℂ)) :=
      (continuous_const.add hR).smul (continuous_subtype_val.comp continuous_snd)
    exact (hZ.subtype_mk _).subtype_mk _

private def planeFunnel : ClosedCylinderEnds innerDisk (fun _ : Unit => Circle) where
  ends _ := outerCylinder
  closed _ := isClosed_le continuous_const continuous_subtype_val.norm
  disjoint := by intro i j h; exact (h (Subsingleton.elim i j)).elim
  covers := by
    apply eq_univ_of_forall
    intro z
    obtain hl | hr := le_total ‖z.val‖ 1
    · exact Or.inl hl
    · exact Or.inr (mem_iUnion.mpr ⟨(), hr⟩)
  chart _ := outerRadiusAngle
  zero_iff _ z := by
    change ‖z.val.val‖ ≤ 1 ↔ ‖z.val.val‖ - 1 = 0
    exact ⟨fun h => sub_eq_zero.mpr (le_antisymm h z.property),
      fun h => (sub_eq_zero.mp h).le⟩

private def planePants : PuncturedPlane ≃ₜ PantsInterior where
  toFun z := ⟨z.val + 1 / 2,
    fun h => z.property.2 (by linear_combination h),
    fun h => z.property.1 (by linear_combination h)⟩
  invFun z := ⟨z.val - 1 / 2,
    fun h => z.property.2 (by linear_combination h),
    fun h => z.property.1 (by linear_combination h)⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A boundary-preserving chart of the original closed core extends over
the full attached funnel to the original punctured-plane pants. -/
theorem completedTwicePuncturedDisk_homeomorph
    {X A : Type*} [TopologicalSpace X] [TopologicalSpace A] {K : Set X}
    (S : ClosedCylinderEnds K (fun _ : Unit => A)) (hK : IsClosed K)
    (e : K ≃ₜ TwicePuncturedDisk)
    (hBoundary : ∀ p : K, p.val ∈ S.ends () ↔ ‖(e p).val‖ = 1) :
    Nonempty (X ≃ₜ PantsInterior) := by
  let f := e.trans diskInPlane
  have hD : IsClosed innerDisk := isClosed_le continuous_subtype_val.norm continuous_const
  have hMatch (i : Unit) (p : K) :
      p.val ∈ S.ends i ↔ (f p).val ∈ planeFunnel.ends i := by
    cases i
    rw [hBoundary p]
    change ‖(e p).val‖ = 1 ↔ 1 ≤ ‖(e p).val‖
    exact ⟨fun h => h.ge,fun h => le_antisymm (e p).property.1 h⟩
  obtain ⟨_, E, _, _⟩ := coreAndClosedCylinders_homeomorph_matching_attach
    S planeFunnel hK hD f hMatch
  exact ⟨E.trans planePants⟩

end WP.V5.Spectral.SchulzeExact
