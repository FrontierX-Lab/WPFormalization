import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.AtlasPrimitive
import Papers.WP.Proof.Local.WeilPetersson.LabelledCusps
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.CutCuspBands
open Set
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open scoped UpperHalfPlane MatrixGroups

/-- A genuine signed period-one frame gives the literal Mathlib parabolic
matrix condition, not only the possibly central trace discriminant. -/
theorem signed_period_one_matrix_parabolic (A P : SL(2,ℝ))
    (hform : inFrame P A=unipotent 1 ∨ inFrame P A=-unipotent 1) :
    A.val.IsParabolic := by
  have hu : (unipotent (1:ℝ)).val.IsParabolic := by
    apply (Matrix.isParabolic_iff_of_upperTriangular (by rfl)).mpr
    exact ⟨rfl,by change (1:ℝ)≠0; norm_num⟩
  have hf : (inFrame P A).val.IsParabolic := by
    rcases hform with h | h
    · rw [h];exact hu
    · rw [h];exact hu.neg
  have hg : (Matrix.SpecialLinearGroup.mapGL ℝ (inFrame P A)).IsParabolic := hf
  rw [inFrame,map_mul,map_mul,map_inv] at hg
  exact (Matrix.GeneralLinearGroup.isParabolic_conj_iff' _ _).mp hg

/-- Exhaustiveness of the EXISTING actual labelled peripheral system gives
an actual SL deck conjugator, with only inverse orientation ambiguity. No
new cusp-completeness or desired band-identity field is assumed. -/
theorem labelled_primitive_cusp_conjugacy (Γ : SurfaceGroup) {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (γ : C.lift.group)
    (hγ : γ∈primitiveParabolics C.lift.group) (P : SL(2,ℝ))
    (hform : inFrame P γ=unipotent 1 ∨ inFrame P γ=-unipotent 1) :
    ∃ (j : Fin C.atlas.count) (a : C.lift.group),
      γ=a*C.atlas.generator j*a⁻¹ ∨ γ=a*(C.atlas.generator j)⁻¹*a⁻¹ := by
  have hp : IsParabolicPSL (C.lift.equivalence γ : PSL2) :=
    ⟨γ,C.lift.projects γ,signed_period_one_matrix_parabolic γ P hform⟩
  obtain ⟨j,b,k,_hk,he⟩ := (C.peripheral.complete (C.lift.equivalence γ)).mp hp
  have hgen : C.lift.equivalence (C.atlas.generator (C.labels j))=C.peripheral.generator j :=
    Subtype.ext (C.generator_eq j).symm
  let a := C.lift.equivalence.symm b
  have hγeq : γ=a*(C.atlas.generator (C.labels j))^k*a⁻¹ := by
    apply C.lift.equivalence.injective
    simpa only [map_mul,map_zpow,map_inv,MulEquiv.apply_symm_apply,hgen,a] using he
  have hne : a⁻¹*γ*a≠1 := by
    intro hh
    apply hγ.1
    have hh' := congrArg (fun x : C.lift.group => a*x*a⁻¹) hh
    have hid : a*(a⁻¹*γ*a)*a⁻¹=γ := by group
    simpa only [hid,mul_one,mul_inv_cancel] using hh'
  have hprim : ∀ η : C.lift.group,∀ m : ℕ,(2:ℕ) ≤ m → η^m≠a⁻¹*γ*a := by
    simpa only [inv_inv] using primitive_conjugate a⁻¹ γ hγ.2.2
  have hpow : a⁻¹*γ*a=(C.atlas.generator (C.labels j))^k := by
    rw [hγeq]
    group
  refine ⟨C.labels j,a,?_⟩
  rcases primitive_zpow_exponent (C.atlas.generator (C.labels j)) (a⁻¹*γ*a)
      hne hprim k hpow with hk | hk
  · exact Or.inl (by simpa only [hk,zpow_one] using hγeq)
  · exact Or.inr (by simpa only [hk,zpow_neg_one] using hγeq)

end WP.V5.Stage1.CutCuspBands
