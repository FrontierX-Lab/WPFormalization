import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCoverSections

/-! Lifting global functions along a one-dimensional square-zero thickening. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.SocleCover

variable {X Y Z : Scheme.{0}} {U V W : X.Opens} {A : Type} [CommRing A]
local notation "SA" => Spec (CommRingCat.of A)

abbrev scalars (q : X ⟶ SA) (U : X.Opens) : CommRingCat.of A ⟶ Γ(X, U) :=
  (Scheme.ΓSpecIso _).inv ≫ q.appLE ⊤ U le_top

abbrev quotient (I : Ideal A) := CommRingCat.ofHom (Ideal.Quotient.mk I)

theorem quotient_kernel {B C : CommRingCat.{0}} (I : Ideal A)
    (f : CommRingCat.of A ⟶ B) (g : B ⟶ C)
    {v : CommRingCat.of (A ⧸ I) ⟶ C} (h : IsPushout f (quotient I) g v)
    (b : B) : g b = 0 ↔ b ∈ I.map f.hom := by
  let p := quotient (I.map f.hom)
  have hz : ∀ a ∈ I, (f ≫ p).hom a = 0 := by
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem f.hom ha)
  let u := CommRingCat.ofHom (Ideal.Quotient.lift I (f ≫ p).hom hz)
  have hu : f ≫ p = quotient I ≫ u :=
    (CommRingCat.hom_ext (Ideal.Quotient.lift_comp_mk I _ hz)).symm
  constructor
  · intro hb
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change p b = 0
    rw [← h.inl_desc _ _ hu, CommRingCat.comp_apply, hb, map_zero]
  · intro hb
    have hle : I.map f.hom ≤ RingHom.ker g.hom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro a ha
      change (f ≫ g) a = 0
      rw [h.w, CommRingCat.comp_apply]
      change v (Ideal.Quotient.mk I a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
    exact hle hb

theorem closed_equation (q : X ⟶ SA) (i : Y ⟶ X) (I : Ideal A)
    {r : Y ⟶ Spec (CommRingCat.of (A ⧸ I))}
    (h : IsPullback i r q (Spec.map (quotient I))) (hU : IsAffineOpen U)
    (d : Γ(X, U)) : i.app U d = 0 ↔ d ∈ I.map (scalars q U).hom := by
  let f := Spec.map (quotient I)
  have he : i ⁻¹ᵁ U = i ⁻¹ᵁ U ⊓ r ⁻¹ᵁ ⊤ := by rw [r.preimage_top, inf_top_eq]
  have hf : (⊤ : (Spec (CommRingCat.of (A ⧸ I))).Opens) ≤ f ⁻¹ᵁ ⊤ := le_top
  have hq : U ≤ q ⁻¹ᵁ ⊤ := le_top
  have hu := (isIso_pushoutSection_iff h hf hq he).mp
    (isIso_pushoutSection_of_isAffineOpen h hf hq he (isAffineOpen_top _) (isAffineOpen_top _) hU)
  have k : IsPushout (Scheme.ΓSpecIso _).inv (quotient I) f.appTop
      (Scheme.ΓSpecIso _).inv :=
    IsPushout.of_horiz_isIso ⟨(Scheme.ΓSpecIso_inv_naturality _).symm⟩
  have hh : (Spec.map (quotient I)).appLE ⊤ ⊤ hf = f.appTop := f.appLE_eq_app
  rw [i.appLE_eq_app, hh] at hu
  exact quotient_kernel I _ _ (k.paste_horiz hu) d

theorem socle_equation {B : Type} [CommRing B] (f : A →+* B) (hf : f.Flat)
    [IsLocalRing A] (e : A) (he : e ≠ 0)
    (hm : ∀ m ∈ IsLocalRing.maximalIdeal A, m * e = 0) (b : B) :
    b ∈ (IsLocalRing.maximalIdeal A).map f ↔ f e * b = 0 := by
  let : Algebra A B := f.toAlgebra
  let : Module.Flat A B := hf
  let l := actualSocleFibreEquiv B e he hm
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← l.injective.eq_iff, map_zero]
  rw [← Subtype.val_inj, mul_comm]
  rfl

theorem scalar_res (q : X ⟶ SA) (e : A) :
    res (show U ≤ ⊤ from le_top) (scalars q ⊤ e) = scalars q U e := by
  have hh : q.appLE ⊤ ⊤ le_top = q.appTop := q.appLE_eq_app
  unfold scalars
  rw [hh]
  rfl

theorem flat_scalars (q : X ⟶ SA) [Flat q] (hU : IsAffineOpen U) :
    (scalars q U).hom.Flat := by
  unfold scalars
  rw [CommRingCat.hom_comp]
  exact (RingHom.Flat.of_bijective
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv)).comp
      (q.flat_appLE (isAffineOpen_top _) hU _)

end WP.AlgebraicGeometry.MarkedCurves.SocleCover
