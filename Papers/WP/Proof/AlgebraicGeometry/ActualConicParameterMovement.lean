import Papers.WP.Proof.AlgebraicGeometry.ActualConicMarkedLiftIso

/-! Moving the conic parameter inside the actual affine patch. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open WP.Geometry WP.Geometry.Prestable WP.Geometry.ThreePatchBase
open WP.Geometry.ProjectiveSmoothingSections

variable {U T : Scheme.{0}} {A : Type} [CommRing A]
local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "R₀" => ProjectiveMarkedSmoothing.structureMorphism ℂ
local notation "inc" => ProjectiveMarkedSmoothing.toTotal ℂ
local notation "emb" => ProjectiveMarkedSmoothing.baseEmbedding ℂ
local notation "SA" => Spec (CommRingCat.of A)

open WP.Geometry.NonzeroProjectiveLine
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis
local notation "X" => (Polynomial.X : Polynomial ℂ)
variable {e t r : A}

theorem onto_cut (he : e * e = 0) : Function.Surjective (cut e) := by
  intro x
  let y := (SA).fromSpecResidueField x
  let f := (Spec.preimage y).hom
  have hf : ∀ a ∈ Ideal.span {e}, f a = 0 := by
    intro a ha
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hz : f e = 0 := by
      apply sq_eq_zero_iff.mp
      rw [pow_two, ← map_mul, he, map_zero]
    rw [map_mul, hz, zero_mul]
  let l := Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift _ f hf))
  have hl : l ≫ cut e = y := by
    unfold l cut
    rw [← Spec.map_comp]
    apply Eq.trans _ (Spec.map_preimage y)
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk _ f hf)
  let z := IsLocalRing.closedPoint ((SA).residueField x)
  exact ⟨l z, (congrArg (fun u => u z) hl).trans ((SA).fromSpecResidueField_apply x z)⟩

theorem parameter_from_closed [IsLocalRing A]
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0)
    (σ : ℂ →+* A)
    (z : Spec (CommRingCat.of (A ⧸ Ideal.span {e})) ⟶ Patch ℂ)
    (hg : cut e ≫ Spec.map (CommRingCat.ofHom σ) = z ≫ base)
    (hn : ¬ IsUnit (coeff z X)) :
    ∃ t : A, e * t = 0 ∧ cut e ≫ parameterPoint σ t = z ≫ emb := by
  let q := Ideal.Quotient.mk (Ideal.span {e})
  obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (coeff z X)
  have hi : t ∈ IsLocalRing.maximalIdeal A := fun h => hn (ht ▸ h.map q)
  refine ⟨t, (mul_comm _ _).trans (hm t hi), ?_⟩
  rw [coeff_ground, cut, ← Spec.map_comp] at hg
  have hσ : q.comp σ = (coeff z).comp Polynomial.C :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective hg)
  rw [cut, parameterPoint, ← Spec.map_comp, ← coeff_map]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  change q.comp (atBase σ t) = coeff z
  apply Polynomial.ringHom_ext
  · intro c
    rw [RingHom.comp_apply, atBase_const]
    exact RingHom.congr_fun hσ _
  rw [RingHom.comp_apply, atBase_var]
  exact ht

theorem parameter_to_patch (he : e * e = 0) (σ : ℂ →+* A)
    (z : Spec (CommRingCat.of (A ⧸ Ideal.span {e})) ⟶ Patch ℂ)
    (hz : cut e ≫ parameterPoint σ t = z ≫ emb) (h : e ∣ r - t) :
    ∃ w : SA ⟶ Patch ℂ, w ≫ emb = parameterPoint σ r ∧ cut e ≫ w = z ∧
      Spec.map (CommRingCat.ofHom σ) = w ≫ base := by
  have hk := (parameter_reduction σ h).trans hz
  have hs : Set.range (parameterPoint σ r) ⊆ Set.range emb := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨v, rfl⟩ := onto_cut he x
    exact ⟨z v, congrArg (fun m => m v) hk.symm⟩
  let w := IsOpenImmersion.lift emb (parameterPoint σ r) hs
  have hw : w ≫ emb = parameterPoint σ r := IsOpenImmersion.lift_fac _ _ _
  refine ⟨w, hw, (cancel_mono emb).mp (by rw [Category.assoc, hw, hk]), ?_⟩
  change _ = w ≫ (emb ≫ linePolynomialChart ℂ false) ≫ axis
  rw [Category.assoc emb, linePolynomialChart_ground, ← Category.assoc, hw,
    parameterPoint, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun c => (atBase_const σ r c).symm)

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
