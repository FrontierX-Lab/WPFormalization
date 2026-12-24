import Papers.WP.Proof.Spectral.CriticalMatching.CuspFourier.DenseCuspMatchedParabolicLabels
import Papers.WP.Proof.Geometry.HyperbolicFreeConjugacy
import Papers.WP.Proof.Critical.ShortConfigurationRecordingLoopHomotopy

/-! The old boundary choice for distinct actual ambient cusp labels is
injective, independently of the chosen lifts of the old circles. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000

open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.DenseCuspZero

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.FreeLoops
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.External.ShortLoopStraighteningGeometry

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private def originalCuspConjugate (a : primitiveParabolics Γ) (c : Γ) : primitiveParabolics Γ :=
  ⟨MulAut.conj c a.val, by
    refine ⟨?_, ?_, primitive_conjugate c a.val a.property.2.2⟩
    · intro h
      apply a.property.1
      apply (MulAut.conj c).injective
      exact h.trans (map_one (MulAut.conj c)).symm
    · change |Matrix.trace ((c : SL(2, ℝ)) * (a.val : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹).val| = 2
      rw [show (c : SL(2, ℝ)) * (a.val : SL(2, ℝ)) * (c : SL(2, ℝ))⁻¹ =
        inFrame ((c : SL(2, ℝ))⁻¹) (a.val : SL(2, ℝ)) by simp [inFrame], trace_inFrame]
      exact a.property.2.1⟩

private theorem originalCuspConjugate_class
    (a : primitiveParabolics Γ) (c : Γ) :
    (Quotient.mk (parabolicCuspSetoid Γ) a : ParabolicCuspClass Γ) =
      Quotient.mk (parabolicCuspSetoid Γ) (originalCuspConjugate Γ a c) :=
  (parabolicCuspClass_eq_iff Γ a _).mpr ⟨c, Or.inl rfl⟩

/-- One old boundary index carries at most one genuine cusp label. Matching
data retain the actual old loop and its physical covering lift. The choice
of a different basepoint lift or a different positive power is harmless. -/
theorem original_cusp_to_old_frontier_index_injective
    {J : Type*} (a : J → primitiveParabolics Γ)
    (ha : Function.Injective (fun j => (Quotient.mk (parabolicCuspSetoid Γ) (a j) : ParabolicCuspClass Γ)))
    {k : ℕ} (f : Fin k → ClosedLoop (OrbitSurface Γ)) (m : J → Fin k)
    (hMatched : ∀ j, ∃ (F : C(unitInterval, ℍ)) (g d : Γ) (n p : ℤ),
      (OrbitSurface.projection Γ ∘ F = (f (m j)).map) ∧ F 1 = (g : SL(2, ℝ)) • F 0 ∧
        n ≠ 0 ∧ g ^ p = d * (a j).val ^ n * d⁻¹) :
    Function.Injective m := by
  intro i j hEq
  obtain ⟨F, g, d, n, p, hF, hFend, hn, hp⟩ := hMatched i
  obtain ⟨G, h, e, s, t, hG, hGend, hs, ht⟩ := hMatched j
  have hHom : (f (m i)).FreelyHomotopic (f (m j)) := by
    rw [hEq]
    exact WP.Critical.ShortConfiguration.ClosedLoop.homotopy_refl _
  obtain ⟨c, hc⟩ := conjugate_of_freelyHomotopic Γ (f (m i)) (f (m j))
    hHom F G hF hG g h hFend hGend
  let a₀ := originalCuspConjugate Γ (a i) (c * d)
  let a₁ := originalCuspConjugate Γ (a j) e
  have h₀ : a₀.val ^ n = h ^ p := by
    calc
      _ = (c * d) * (a i).val ^ n * (c * d)⁻¹ :=
        (map_zpow (MulAut.conj (c * d)) _ _).symm
      _ = c * (d * (a i).val ^ n * d⁻¹) * c⁻¹ := by group
      _ = c * g ^ p * c⁻¹ := by rw [← hp]
      _ = h ^ p := by rw [hc]; exact map_zpow (MulAut.conj c) _ _
  have h₁ : a₁.val ^ s = h ^ t := by
    calc
      _ = e * (a j).val ^ s * e⁻¹ := (map_zpow (MulAut.conj e) _ _).symm
      _ = _ := ht.symm
  have hClasses := actual_primitive_cusp_class_eq_of_old_powers Γ a₀ a₁ h n p s t hn hs h₀ h₁
  exact ha ((originalCuspConjugate_class Γ (a i) (c * d)).trans
    (hClasses.trans (originalCuspConjugate_class Γ (a j) e).symm))

end WP.V5.Stage1.DenseCuspZero
