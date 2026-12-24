import Papers.WP.Proof.AlgebraicGeometry.ActualAffineChartRingReadout
import Papers.WP.Proof.AlgebraicGeometry.ActualAffineMarkedTensorPullback
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedAffineSectionNeighbourhood
import Papers.WP.Proof.AlgebraicGeometry.ActualMarkedNodePullbackReadout

/-! The actual two ring maps of a pointed affine relative standard node chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TensorProduct
open WP.AlgebraicGeometry.UniversalSmoothing
open WP.AlgebraicGeometry.UniversalSmoothing.NodeSectionExpansion

namespace WP.AlgebraicGeometry.MarkedCurves

local instance actualAffineRelativeMarkedNodeRing {K : Type} [CommRing K] (x y : K) : CommRing (OriginalRing x y) :=
  inferInstanceAs (CommRing (NodeTensor.CoordinateRing K (x * y)))

variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A]

private abbrev f := Spec.map (CommRingCat.ofHom (algebraMap R A))
private abbrev σ (ε : A →ₐ[R] R) := Spec.map (CommRingCat.ofHom ε.toRingHom)

private theorem markedGround_isSection {B : Type} [CommRing B] (u w : B) :
    Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) ≫ relativeAffineNodeProjection (u * w) = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap B (OriginalRing u w))) = 𝟙 _
  rw [← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext (originalMark u w).commutes))

/-- The actual common étale scheme chart of the original affine marked
curve gives its two marked étale ring maps after an affine base restriction. -/
theorem actualAffineRelativeMarkedNodeRingChart_exists
    (ε : A →ₐ[R] R) {B : CommRingCat} (v₀ : Spec B ⟶ Spec (CommRingCat.of R)) [Etale v₀]
    (t₀ : Spec B) {Z : Scheme.{0}} (l : Z ⟶ pullback (f (R := R) (A := A)) v₀) [Etale l]
    (τ : Spec B ⟶ Z) (u w : B) (n : Z ⟶ Spec (CommRingCat.of (OriginalRing u w))) [Etale n]
    (hBase : l ≫ pullback.snd _ _ = n ≫ relativeAffineNodeProjection (u * w))
    (hMark : τ ≫ n = Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom))
    (hOrig : (τ ≫ l) ≫ pullback.fst _ _ = v₀ ≫ σ ε) :
    ∃ (D C : CommRingCat.{0}) (ρ : R →+* D) (γ : D →+* C) (t : Spec D),
      letI : Algebra R D := ρ.toAlgebra
      letI : Algebra D C := γ.toAlgebra
      ρ.Etale ∧ Spec.map (CommRingCat.ofHom ρ) t = v₀ t₀ ∧
        ∃ (a b : D) (q : C →ₐ[D] D) (j : D ⊗[R] A →ₐ[D] C) (k : OriginalRing a b →ₐ[D] C),
          j.toRingHom.Etale ∧ k.toRingHom.Etale ∧
          q.comp j = baseChangedAugmentation (T := D) ε ∧ q.comp k = originalMark a b := by
  let m := relativeAffineNodeProjection (u * w)
  let z := l ≫ pullback.snd f v₀
  have hτ : τ ≫ z = 𝟙 (Spec B) := by
    change τ ≫ l ≫ pullback.snd f v₀ = _
    rw [hBase, ← Category.assoc, hMark, markedGround_isSection]
    rfl
  obtain ⟨U, hU, htU, _⟩ := exists_isAffineOpen_mem_and_subset (U := ⊤) (x := τ t₀) trivial
  obtain ⟨D, C, v, e, p, s, t, hv, he, ht, _, hp, hs, hs'⟩ :=
    actualMarkedAffineSectionNeighbourhood_exists z τ hτ ⟨U, hU⟩ t₀ htU
  let : IsOpenImmersion v := hv
  let : IsOpenImmersion e := he
  let β := (Spec.preimage v).hom
  let ρ := (Spec.preimage (v ≫ v₀)).hom
  let γ := (Spec.preimage p).hom
  let : Algebra R D := ρ.toAlgebra
  let : Algebra D C := γ.toAlgebra
  let v₁ := Spec.map (CommRingCat.ofHom ρ)
  let v₂ := Spec.map (CommRingCat.ofHom β)
  have hβ : v₂ = v := Spec.map_preimage v
  have hρ : v₁ = v ≫ v₀ := Spec.map_preimage (v ≫ v₀)
  have hγ : Spec.map (CommRingCat.ofHom γ) = p := Spec.map_preimage p
  have hρGeom : Etale v₁ := by
    rw [hρ]
    infer_instance
  have hρe : ρ.Etale := (HasRingHomProperty.Spec_iff (P := @Etale) (φ := CommRingCat.ofHom ρ)).mp hρGeom
  let f₀ := e ≫ l ≫ pullback.fst f v₀
  let n₀ := e ≫ n
  have hf₀ : f₀ ≫ f = p ≫ v₁ := by
    simp only [f₀, Category.assoc]
    rw [show pullback.fst f v₀ ≫ f = pullback.snd f v₀ ≫ v₀ from pullback.condition,
      ← Category.assoc l, ← Category.assoc e, show e ≫ l ≫ pullback.snd f v₀ = e ≫ z from rfl, hp,
      Category.assoc, hρ]
  have hn₀ : n₀ ≫ m = p ≫ v₂ := by
    change (e ≫ n) ≫ m = _
    rw [Category.assoc, ← hBase, ← show z = l ≫ pullback.snd f v₀ from rfl, hp, hβ]
  let L := pullback.lift f₀ p hf₀
  let N := pullback.lift n₀ p hn₀
  let d := actualAffineMarkedTensorPullbackIso (R := R) (A := A) (B := D)
  let d' := actualMarkedNodePullbackIso β u w
  let φ := L ≫ d.hom
  let ψ := N ≫ d'.hom
  have hL : L ≫ pullback.fst f v₁ = f₀ := pullback.lift_fst _ _ _
  have hN : N ≫ pullback.fst m v₂ = n₀ := pullback.lift_fst _ _ _
  let : Etale v₁ := hρGeom
  let : Etale v₂ := hβ.symm ▸ inferInstanceAs (Etale v)
  let : Etale (L ≫ pullback.fst f v₁) := hL.symm ▸ inferInstanceAs (Etale f₀)
  let : Etale (N ≫ pullback.fst m v₂) := hN.symm ▸ inferInstanceAs (Etale n₀)
  let : Etale L := Etale.of_comp L (pullback.fst f v₁)
  let : Etale N := Etale.of_comp N (pullback.fst m v₂)
  let : Etale φ := inferInstanceAs (Etale (L ≫ d.hom))
  let : Etale ψ := inferInstanceAs (Etale (N ≫ d'.hom))
  have hSectionLeft : (s ≫ L) ≫ pullback.fst f v₁ = v₁ ≫ σ ε := by
    rw [Category.assoc, hL, show f₀ = e ≫ l ≫ pullback.fst f v₀ from rfl,
      ← Category.assoc s, hs', Category.assoc v, ← Category.assoc τ, hOrig, hρ, Category.assoc]
  have hSectionRight : (s ≫ N) ≫ pullback.fst m v₂ = v₂ ≫ Spec.map (CommRingCat.ofHom (originalMark u w).toRingHom) := by
    rw [Category.assoc, hN, show n₀ = e ≫ n from rfl, ← Category.assoc, hs', Category.assoc, hMark, hβ]
  have hSL : s ≫ L ≫ pullback.snd f v₁ = 𝟙 _ := by rw [pullback.lift_snd, hs]
  have hSN : s ≫ N ≫ pullback.snd m v₂ = 𝟙 _ := by rw [pullback.lift_snd, hs]
  have hσL : s ≫ φ = Spec.map (CommRingCat.ofHom (baseChangedAugmentation (T := D) ε).toRingHom) := by
    rw [show φ = L ≫ d.hom from rfl, ← Category.assoc]
    exact actualAffineMarkedTensorPullbackIso_mark ε (s ≫ L) hSectionLeft ((Category.assoc _ _ _).trans hSL)
  have hσN : s ≫ ψ = Spec.map (CommRingCat.ofHom (originalMark (β u) (β w)).toRingHom) := by
    rw [show ψ = N ≫ d'.hom from rfl, ← Category.assoc]
    exact actualMarkedNodePullbackIso_mark β u w (s ≫ N) hSectionRight ((Category.assoc _ _ _).trans hSN)
  have hφ : φ ≫ Spec.map (CommRingCat.ofHom (algebraMap D (D ⊗[R] A))) =
      Spec.map (CommRingCat.ofHom (algebraMap D C)) := by
    change (L ≫ d.hom) ≫ _ = Spec.map (CommRingCat.ofHom γ)
    rw [Category.assoc, actualAffineMarkedTensorPullbackIso_snd]
    change L ≫ pullback.snd f v₁ = Spec.map (CommRingCat.ofHom γ)
    rw [pullback.lift_snd, hγ]
  have hψ : ψ ≫ relativeAffineNodeProjection (β u * β w) = Spec.map (CommRingCat.ofHom (algebraMap D C)) := by
    change (N ≫ d'.hom) ≫ _ = Spec.map (CommRingCat.ofHom γ)
    rw [Category.assoc, actualMarkedNodePullbackIso_snd, pullback.lift_snd, hγ]
  have hsG : s ≫ Spec.map (CommRingCat.ofHom (algebraMap D C)) =
      Spec.map (CommRingCat.ofHom (algebraMap D D)) := by
    change s ≫ Spec.map (CommRingCat.ofHom γ) = _
    rw [hγ, hs]
    exact (Spec.map_id (CommRingCat.of D)).symm
  let q := actualAffineOverAlgHom s hsG
  let j := actualAffineOverAlgHom φ hφ
  let k := actualAffineOverAlgHom ψ hψ
  refine ⟨D, C, ρ, γ, t, hρe, ?_, β u, β w, q, j, k,
    actualAffineOverAlgHom_etale φ hφ, actualAffineOverAlgHom_etale ψ hψ, ?_, ?_⟩
  · change v₁ t = v₀ t₀
    rw [hρ]
    exact congrArg v₀ ht
  · have h := (Category.assoc s φ _).trans (congrArg (s ≫ ·) hφ |>.trans hsG)
    rw [hσL] at h
    exact (actualAffineOverAlgHom_comp_eq φ s _ hφ hsG h hσL).trans
      (actualAffineOverAlgHom_of_specMap _ h)
  · have h := (Category.assoc s ψ _).trans (congrArg (s ≫ ·) hψ |>.trans hsG)
    rw [hσN] at h
    exact (actualAffineOverAlgHom_comp_eq ψ s _ hψ hsG h hσN).trans
      (actualAffineOverAlgHom_of_specMap _ h)

end WP.AlgebraicGeometry.MarkedCurves
