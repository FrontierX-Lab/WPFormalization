import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedOpenEvaluationScalarChange
import Papers.WP.Proof.AlgebraicGeometry.ActualNodalCurveFiniteProjectiveLineMap

/-! Simultaneous simple pole parameters on disjoint rational affine charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.Prestable WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.CurveGenus
open WP.AlgebraicGeometry.ProjectiveH1

namespace WP.AlgebraicGeometry.MarkedCurves.BoundedPole

variable {K : Type} [Field K] {X : Scheme.{0}} {ι : Type}

private theorem glue (U : ι → X.Opens)
    (h : _root_.Pairwise (Function.onFun Disjoint U)) (t : ∀ i, Γ(X, U i)) :
    ∃ u : Γ(X, iSup U), ∀ i, actualPoleRestrict (le_iSup U i) u = t i := by
  have hc : TopCat.Presheaf.IsCompatible (structureAb X).obj U t := by
    intro i j
    by_cases hij : i = j
    · subst j
      rfl
    · let : Subsingleton Γ(X, U i ⊓ U j) :=
        (disjoint_iff.mp (show Disjoint (U i) (U j) from h hij)).symm ▸
          (inferInstance : Subsingleton Γ(X, ⊥))
      exact Subsingleton.elim (α := Γ(X, U i ⊓ U j)) _ _
  obtain ⟨u,hu,-⟩ := TopCat.Sheaf.existsUnique_gluing' (structureAb X) U (iSup U)
    (fun i => homOfLE (le_iSup U i)) le_rfl t hc
  exact ⟨u, hu⟩

/-- The single restriction to all chosen rational points detects divisibility
by a parameter on the entire disjoint affine neighbourhood. -/
theorem disjoint_parameters (q : X ⟶ Spec (CommRingCat.of K))
    (U : ι → X.Opens) (h : _root_.Pairwise (Function.onFun Disjoint U))
    (j : ∀ i, Spec (CommRingCat.of K) ⟶ (U i).toScheme)
    (hj : ∀ i, j i ≫ (U i).ι ≫ q = 𝟙 _) (t : ∀ i, Γ(X, U i))
    (ht : ∀ i, RingHom.ker ((U i).topIso.inv ≫ (j i).appTop).hom = Ideal.span {t i}) :
    ∃ (u : Γ(X, iSup U)) (ε : ι → Γ(X, iSup U) →+* K),
      (∀ i, actualPoleRestrict (le_iSup U i) u = t i) ∧
      (∀ i a, ε i (affineGroundConstants q (iSup U) a) = a) ∧
      ∀ b, (∀ i, ε i b = 0) → u ∣ b := by
  let s (i : ι) := j i ≫ (U i).ι
  have hs (i : ι) : s i ≫ q = 𝟙 _ := by simp only [s, Category.assoc, hj]
  have ho (i : ι) : (⊤ : (Spec (CommRingCat.of K)).Opens) ≤ s i ⁻¹ᵁ U i :=
    fun x _ => (j i x).property
  let e (i : ι) := actualMarkedOpenEvaluation (s i) (U i) (ho i)
  obtain ⟨u, hu⟩ := glue U h t
  refine ⟨u, fun i => (e i).comp (actualPoleRestrict (le_iSup U i)).hom, hu, ?_, ?_⟩
  · intro i a
    change e i ((affineGroundConstants q (iSup U) ≫ actualPoleRestrict (le_iSup U i)) a) = a
    rw [show affineGroundConstants q (iSup U) ≫ actualPoleRestrict (le_iSup U i) =
        affineGroundConstants q (U i) from affineGroundConstants_restrict q _]
    exact actualMarkedOpenEvaluation_ground q _ (hs i) _ (ho i) a
  · intro b hb
    have hloc (i : ι) : t i ∣ actualPoleRestrict (le_iSup U i) b := by
      rw [← Ideal.mem_span_singleton, ← ht, RingHom.mem_ker]
      have he : actualMarkedOpenEvaluation (s i) (U i) (ho i)
          (actualPoleRestrict (le_iSup U i) b) = 0 := hb i
      rw [actualMarkedOpenEvaluation_factorization _ _ _ (j i) rfl, ← Category.assoc] at he
      apply (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
      rw [map_zero]
      exact he
    choose c hc using hloc
    obtain ⟨a,ha⟩ := glue U h c
    refine ⟨a, TopCat.Sheaf.eq_of_locally_eq' (structureAb X) U (iSup U)
      (fun i => homOfLE (le_iSup U i)) le_rfl b (u * a) ?_⟩
    intro i
    change actualPoleRestrict (le_iSup U i) b = actualPoleRestrict (le_iSup U i) (u * a)
    rw [map_mul, hu, ha, hc]

end WP.AlgebraicGeometry.MarkedCurves.BoundedPole
