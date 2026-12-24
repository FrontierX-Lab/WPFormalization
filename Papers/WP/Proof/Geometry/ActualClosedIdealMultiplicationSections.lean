import Papers.WP.Proof.Geometry.ActualSingleKernelComparisonFrames

/-! Multiplication on the sections of literal closed-immersion kernels.
The affine ideal product is carried by the original sheaf on all opens. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.BaseChange

namespace WP.Geometry.SectionConormal

variable {X A B C : Scheme.{0}} (σ : A ⟶ X) (τ : B ⟶ X) (δ : C ⟶ X)
  [qcσ : QuasiCompact σ] [qcτ : QuasiCompact τ] [qcδ : QuasiCompact δ]
  (hProduct : δ.ker = σ.ker * τ.ker)

private abbrev coefficient {W : Scheme.{0}} (s : W ⟶ X) (U : X.Opens)
    (a : Γ(ideal s, U)) : Γ(X, U) :=
  (inclusion s).app U a

private theorem coefficient_add {W : Scheme.{0}} (s : W ⟶ X) (U : X.Opens)
    (a b : Γ(ideal s, U)) : coefficient s U (a + b) = coefficient s U a + coefficient s U b :=
  ((inclusion s).app U).hom.map_add a b

private theorem coefficient_smul {W : Scheme.{0}} (s : W ⟶ X) (U : X.Opens)
    (r : Γ(X, U)) (a : Γ(ideal s, U)) : coefficient s U (r • a) = r * coefficient s U a :=
  ((inclusion s).val.app (op U)).hom.map_smul r a

private theorem coefficient_restrict {V U : X.Opens} (h : V ≤ U) {W : Scheme.{0}}
    (s : W ⟶ X) (a : Γ(ideal s, U)) :
    coefficient s V ((ideal s).presheaf.map (homOfLE h).op a) =
      X.presheaf.map (homOfLE h).op (coefficient s U a) :=
  PresheafOfModules.naturality_apply (inclusion s).val (homOfLE h).op a

set_option maxRecDepth 2800 in
set_option maxHeartbeats 3650000 in
-- Check the literal product in every affine section ring, then use the original target sheaf.
include qcσ qcτ qcδ hProduct in
private theorem idealProduct_kills_evaluation (U : X.Opens)
    (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    δ.app U (coefficient σ U a * coefficient τ U b) = 0 := by
  let P := (Scheme.Modules.pushforward δ).obj (unit C)
  let H : TopCat.Sheaf AddCommGrpCat X := ⟨P.presheaf, P.isSheaf⟩
  let V : {v : X.affineOpens // v.val ≤ U} → X.Opens := fun v ↦ v.val.val
  have hV : U ≤ iSup V := by
    intro x hx
    obtain ⟨v, hv, hxv, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨v, hv⟩, hVU⟩, hxv⟩
  let t : Γ(X, U) := coefficient σ U a * coefficient τ U b
  change (evaluation δ).app U t = (0 : Γ(P, U))
  apply H.eq_of_locally_eq' V U (fun v ↦ homOfLE v.property) hV
  intro v
  let r := (homOfLE v.property).op
  let a₀ := (ideal σ).presheaf.map r a
  let b₀ := (ideal τ).presheaf.map r b
  have ha : coefficient σ (V v) a₀ ∈ σ.ker.ideal v.val := by
    change coefficient σ (V v) a₀ ∈ {c : Γ(X, V v) | c ∈ σ.ker.ideal v.val}
    rw [← inclusion_range σ v.val]
    exact ⟨a₀, rfl⟩
  have hb : coefficient τ (V v) b₀ ∈ τ.ker.ideal v.val := by
    change coefficient τ (V v) b₀ ∈ {c : Γ(X, V v) | c ∈ τ.ker.ideal v.val}
    rw [← inclusion_range τ v.val]
    exact ⟨b₀, rfl⟩
  have hz : coefficient σ (V v) a₀ * coefficient τ (V v) b₀ ∈ δ.ker.ideal v.val := by
    rw [hProduct, Scheme.IdealSheafData.ideal_mul]
    exact Ideal.mul_mem_mul ha hb
  have hz₀ : δ.app (V v) (coefficient σ (V v) a₀ * coefficient τ (V v) b₀) = 0 := by
    rw [Scheme.Hom.ker_apply] at hz
    exact hz
  have hEval := PresheafOfModules.naturality_apply (evaluation δ).val r t
  change (evaluation δ).app (V v) (X.presheaf.map r t) =
    P.presheaf.map r ((evaluation δ).app U t) at hEval
  change P.presheaf.map r ((evaluation δ).app U t) = P.presheaf.map r 0
  rw [map_zero, ← hEval]
  change δ.app (V v) (X.presheaf.map r (coefficient σ U a * coefficient τ U b)) = 0
  rw [map_mul, ← coefficient_restrict v.property σ a, ← coefficient_restrict v.property τ b]
  exact hz₀

private def productValue (U : X.Opens) (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    Γ(ideal δ, U) :=
  (idealSectionsIso δ U).inv
    ⟨coefficient σ U a * coefficient τ U b, idealProduct_kills_evaluation σ τ δ hProduct U a b⟩

private theorem productValue_inclusion (U : X.Opens) (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    coefficient δ U (productValue σ τ δ hProduct U a b) = coefficient σ U a * coefficient τ U b :=
  ConcreteCategory.congr_hom (idealSectionsIso_inv_inclusion δ U)
    ⟨coefficient σ U a * coefficient τ U b, idealProduct_kills_evaluation σ τ δ hProduct U a b⟩

set_option maxHeartbeats 2200000 in
-- Linearity is tested in the original unit sheaf through its monic inclusion.
/-- The true product of two closed-immersion kernels gives the actual
bilinear multiplication of sections on every original open. -/
def actualClosedIdealProductSections (U : X.Opens) :
    Γ(ideal σ, U) →ₗ[Γ(X, U)] (Γ(ideal τ, U) →ₗ[Γ(X, U)] Γ(ideal δ, U)) where
  toFun a :=
    { toFun := productValue σ τ δ hProduct U a
      map_add' := by
        intro b c
        apply inclusion_injective δ U
        change coefficient δ U (productValue σ τ δ hProduct U a (b + c)) =
          coefficient δ U (productValue σ τ δ hProduct U a b + productValue σ τ δ hProduct U a c)
        simp only [productValue_inclusion, coefficient_add, mul_add]
      map_smul' := by
        intro r b
        apply inclusion_injective δ U
        change coefficient δ U (productValue σ τ δ hProduct U a (r • b)) =
          coefficient δ U (r • productValue σ τ δ hProduct U a b)
        simp only [productValue_inclusion, coefficient_smul]
        exact mul_left_comm _ _ _ }
  map_add' := by
    intro a c
    apply LinearMap.ext
    intro b
    change productValue σ τ δ hProduct U (a + c) b =
      productValue σ τ δ hProduct U a b + productValue σ τ δ hProduct U c b
    apply inclusion_injective δ U
    change coefficient δ U (productValue σ τ δ hProduct U (a + c) b) =
      coefficient δ U (productValue σ τ δ hProduct U a b + productValue σ τ δ hProduct U c b)
    simp only [productValue_inclusion, coefficient_add, add_mul]
  map_smul' := by
    intro r a
    apply LinearMap.ext
    intro b
    change productValue σ τ δ hProduct U (r • a) b = r • productValue σ τ δ hProduct U a b
    apply inclusion_injective δ U
    change coefficient δ U (productValue σ τ δ hProduct U (r • a) b) =
      coefficient δ U (r • productValue σ τ δ hProduct U a b)
    simp only [productValue_inclusion, coefficient_smul]
    exact mul_assoc _ _ _

/-- The product retains the literal multiplication coefficient in the original ring. -/
theorem actualClosedIdealProductSections_inclusion (U : X.Opens)
    (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    (show Γ(X, U) from
      (inclusion δ).app U (actualClosedIdealProductSections σ τ δ hProduct U a b)) =
      (show Γ(X, U) from (inclusion σ).app U a) * (show Γ(X, U) from (inclusion τ).app U b) :=
  productValue_inclusion σ τ δ hProduct U a b

set_option maxHeartbeats 1950000 in
-- Both original restriction maps preserve the same literal product coefficient.
/-- The actual closed ideal multiplication commutes with restriction
along every original open inclusion. -/
theorem actualClosedIdealProductSections_restrict {U V : X.Opens} (h : V ≤ U)
    (a : Γ(ideal σ, U)) (b : Γ(ideal τ, U)) :
    (ideal δ).presheaf.map (homOfLE h).op (actualClosedIdealProductSections σ τ δ hProduct U a b) =
      actualClosedIdealProductSections σ τ δ hProduct V
        ((ideal σ).presheaf.map (homOfLE h).op a) ((ideal τ).presheaf.map (homOfLE h).op b) := by
  apply inclusion_injective δ V
  change coefficient δ V ((ideal δ).presheaf.map (homOfLE h).op
    (actualClosedIdealProductSections σ τ δ hProduct U a b)) =
      coefficient δ V (actualClosedIdealProductSections σ τ δ hProduct V
        ((ideal σ).presheaf.map (homOfLE h).op a) ((ideal τ).presheaf.map (homOfLE h).op b))
  rw [coefficient_restrict h δ]
  change X.presheaf.map (homOfLE h).op (coefficient δ U (productValue σ τ δ hProduct U a b)) =
    coefficient δ V (productValue σ τ δ hProduct V
      ((ideal σ).presheaf.map (homOfLE h).op a) ((ideal τ).presheaf.map (homOfLE h).op b))
  rw [productValue_inclusion, map_mul, productValue_inclusion,
    coefficient_restrict h σ, coefficient_restrict h τ]

end WP.Geometry.SectionConormal
