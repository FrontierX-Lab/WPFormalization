import Papers.WP.Proof.Geometry.NativeCoherentLift.NativePatchFiniteRelations
import Papers.WP.Proof.Geometry.NativeCoherentLift.FiniteKernelCompactEquations
import Papers.WP.Proof.Geometry.NativeCoherentLift.FreePresentationLift

/-! Free fundamental groups of the original regular noncompact patches
suffice to construct the coherent lift on the complete original deck. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.CoherentLift
open WP.V5.Local WP.V5.Local.Representation

/-- The only remaining topology in the noncompact branch is the genuine
fundamental group of its regular compact radius patch. -/
theorem exists_real_lifting_hom_of_nativeRegularPatch_free
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] (hTF : TorsionFree Γ)
    (hNC : ¬ CompactSpace (OrbitSurface (nativeSurfaceGroup Γ hTF)))
    (hFree : ∀ (r : ℝ) (hr : 0 < r), nativeRadiusPatch Γ hTF r ≠ univ →
      (∀ a b : Γ, a ≠ b → dist (a • UpperHalfPlane.I) (b • UpperHalfPlane.I) ≠ 2 * r) →
      (∀ a b c : Γ, a ≠ b → a ≠ c → b ≠ c → ∀ x : ℍ,
        ¬ (dist x (a • UpperHalfPlane.I) = r ∧ dist x (b • UpperHalfPlane.I) = r ∧
          dist x (c • UpperHalfPlane.I) = r)) →
      ∃ α : Type, Nonempty (FreeGroup α ≃* FundamentalGroup (nativeRadiusPatch Γ hTF r)
        (nativeRadiusPatchRoot Γ hTF r hr.le))) :
    ∃ σ : Γ →* SL(2, ℝ), ∀ a : Γ, (QuotientGroup.mk (σ a) : PSL2) = (a : PSL2) := by
  classical
  let q : SL(2, ℝ) →* PSL2 := QuotientGroup.mk' (Subgroup.center SL(2, ℝ))
  have hq : Function.Surjective q := QuotientGroup.mk'_surjective _
  have : Finite (Subgroup.center SL(2, ℝ)) := Finite.of_equiv _
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ℝ) (0 : Fin 2)).toEquiv.symm
  have : Finite q.ker := by
    change Finite (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).ker
    rw [QuotientGroup.ker_mk']
    infer_instance
  have hLift : ∃ σ : Γ →* SL(2, ℝ), q.comp σ = Γ.subtype := by
    apply exists_lift_of_finite_mul_equations q hq Γ.subtype
    intro F
    obtain ⟨r, hr, hProper, hPair, hTriples, β, hProj, hMul⟩ :=
      exists_nativeRegularPatch_finite_mul_relations Γ hTF F hNC
    obtain ⟨α, ⟨e⟩⟩ := hFree r hr hProper hPair hTriples
    let p := Γ.subtype.comp (nativeRadiusPatchDeckHom Γ hTF r hr.le)
    obtain ⟨σ, hσ⟩ := exists_lift_of_free q hq p e
    choose A hA using fun a : Γ => hq (a : PSL2)
    let f (a : Γ) := if ha : a ∈ nativeFiniteMulSymbols F then σ (β ⟨a, ha⟩) else A a
    have hValue (a : nativeFiniteMulSymbols F) : f a.val = σ (β a) := by
      simp only [f, dite_eq_left a.property]
    refine ⟨f, ?_, ?_⟩
    · intro a
      by_cases ha : a ∈ nativeFiniteMulSymbols F
      · rw [hValue (⟨a, ha⟩ : nativeFiniteMulSymbols F)]
        change (q.comp σ) (β ⟨a, ha⟩) = _
        rw [hσ]
        exact congrArg Subtype.val (hProj ⟨a, ha⟩)
      · simp only [f, dite_eq_right ha, hA]
        rfl
    · intro a ha b hb
      let a' : F := ⟨a, ha⟩
      let b' : F := ⟨b, hb⟩
      change f (nativeFiniteMulProduct a' b').val =
        f (nativeFiniteMulFactor a').val * f (nativeFiniteMulFactor b').val
      rw [hValue, hValue, hValue, hMul, map_mul]
  obtain ⟨σ, hσ⟩ := hLift
  exact ⟨σ, fun a => DFunLike.congr_fun hσ a⟩

#print axioms exists_real_lifting_hom_of_nativeRegularPatch_free

end WP.V5.Stage1.CoherentLift
