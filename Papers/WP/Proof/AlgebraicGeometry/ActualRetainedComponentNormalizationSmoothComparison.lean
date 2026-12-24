import Papers.WP.Proof.AlgebraicGeometry.ActualNormalizationOnWholeSmoothLocus
import Papers.WP.Proof.AlgebraicGeometry.ActualRetainedComponentNormalizationExtension

/-! The actual unchanged smooth charts of a contraction determine the
over-comparison normalization isomorphism on a retained component. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K]

private abbrev N {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalization (actualReducedCurveComponent A)

private abbrev v {X : Scheme.{0}} (A : IrreducibleComponent X) :=
  actualIntegralSchemeNormalizationMap (actualReducedCurveComponent A) ≫
    actualReducedCurveComponentι A

omit [IsAlgClosed K] in
private theorem normalized_openImmersion_on_smooth {X : Scheme.{0}} [IsNoetherian X] [IsReduced X]
    (p : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p]
    {n : ℕ} (e : Fin (n + 1) ≃ IrreducibleComponent X) (i : Fin (n + 1)) :
    IsOpenImmersion ((v (e i) ⁻¹ᵁ actualNodalSmoothComplement p).ι ≫ v (e i)) := by
  let U := actualNodalSmoothComplement p
  let f := v (e i)
  let H := (isPullback_morphismRestrict f U).flip
  let _ : IsOpenImmersion (pullback.snd f U.ι) :=
    actualNormalizedComponent_openImmersion_overSmoothComplement p e i
  have h : IsOpenImmersion (H.isoPullback.hom ≫ pullback.snd f U.ι) := inferInstance
  rw [H.isoPullback_hom_snd] at h
  change IsOpenImmersion ((f ⁻¹ᵁ U).ι ≫ f)
  rw [← morphismRestrict_ι]
  let _ : IsOpenImmersion (f ∣_ U) := h
  infer_instance

set_option maxHeartbeats 3500000 in
-- Restrict both normalization maps to charts on the same unchanged smooth open.
/-- A smooth comparison point on a genuine unchanged open gives the retained
normalized component isomorphism and the exact commutation over the target curve. -/
theorem exists_actualRetainedComponentNormalizationIso_of_smoothPoint
    {X Y : Scheme.{0}} [IsReduced X] [IsReduced Y] [IsNoetherian X] [IsNoetherian Y]
    (p : X ⟶ Spec (CommRingCat.of K)) (q : Y ⟶ Spec (CommRingCat.of K)) [IsProper p] [IsProper q]
    (hP : AtWorstNodal p) (hQ : AtWorstNodal q) (c : X ⟶ Y) (hc : c ≫ q = p)
    {m n : ℕ} (e : Fin (m + 1) ≃ IrreducibleComponent X) (e' : Fin (n + 1) ≃ IrreducibleComponent Y)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (W : Y.Opens) [IsIso (c ∣_ W)]
    (x : N (e i)) (y : N (e' j))
    (hx : v (e i) x ∈ actualNodalSmoothComplement p)
    (hy : v (e' j) y ∈ actualNodalSmoothComplement q)
    (hw : v (e' j) y ∈ W) (hxy : c (v (e i) x) = v (e' j) y) :
    ∃ E : N (e i) ≅ N (e' j), E.hom ≫ v (e' j) = v (e i) ≫ c := by
  let A := v (e i) ⁻¹ᵁ actualNodalSmoothComplement p
  let B := v (e' j) ⁻¹ᵁ actualNodalSmoothComplement q
  let U := A ⊓ (v (e i) ≫ c) ⁻¹ᵁ W
  let i₀ : U.toScheme ⟶ A.toScheme := (N (e i)).homOfLE inf_le_left
  let _ : IsOpenImmersion (A.ι ≫ v (e i)) := normalized_openImmersion_on_smooth p e i
  let _ : IsOpenImmersion (B.ι ≫ v (e' j)) := normalized_openImmersion_on_smooth q e' j
  let _ : IsOpenImmersion i₀ := inferInstanceAs (IsOpenImmersion ((N (e i)).homOfLE _))
  have hj : U.ι ≫ v (e i) = i₀ ≫ A.ι ≫ v (e i) := by
    rw [show i₀ ≫ A.ι ≫ v (e i) = (i₀ ≫ A.ι) ≫ v (e i) from (Category.assoc _ _ _).symm]
    rw [show i₀ ≫ A.ι = U.ι from Scheme.homOfLE_ι _ _]
  let _ : IsOpenImmersion (U.ι ≫ v (e i)) := hj.symm ▸ inferInstance
  let P := c ⁻¹ᵁ W
  have hRange : Set.range (U.ι ≫ v (e i)) ⊆ Set.range P.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact a.property.2
  let l := IsOpenImmersion.lift P.ι (U.ι ≫ v (e i)) hRange
  have hl : l ≫ P.ι = U.ι ≫ v (e i) := IsOpenImmersion.lift_fac _ _ _
  let _ : IsOpenImmersion l := inferInstanceAs (IsOpenImmersion
    (IsOpenImmersion.lift P.ι (U.ι ≫ v (e i)) hRange))
  have hc' : U.ι ≫ v (e i) ≫ c = l ≫ (c ∣_ W) ≫ W.ι := by
    rw [morphismRestrict_ι, ← Category.assoc l, hl]
    exact (Category.assoc U.ι (v (e i)) c).symm
  let _ : IsOpenImmersion (U.ι ≫ v (e i) ≫ c) := hc'.symm ▸ inferInstance
  have hxW : c (v (e i) x) ∈ W := hxy.symm ▸ hw
  let x' : U.toScheme := ⟨x, ⟨hx, hxW⟩⟩
  let y' : B.toScheme := ⟨y, hy⟩
  exact exists_actualRetainedComponentNormalizationIso_of_overlappingCharts
    p q hP hQ c hc (e i) (e' j) U B (v (e' j) y) ⟨x', hxy⟩ ⟨y', rfl⟩

end WP.AlgebraicGeometry.MarkedCurves
