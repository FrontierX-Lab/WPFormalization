import Papers.WP.Proof.AlgebraicGeometry.ActualSocleCutProjection

/-! Affine coordinates on a family from coordinates modulo the socle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover

variable {X X₀ T S Z : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]
local notation "ι" => algebraMap A B


theorem cart_range {Y : Scheme.{0}} {a : Z ⟶ T} {g : Y ⟶ T}
    {u : X ⟶ Z} {v : X ⟶ Y} [IsOpenImmersion a] [IsOpenImmersion v]
    (h : IsPullback u v a g) : v.opensRange = g ⁻¹ᵁ a.opensRange := by
  have he := Scheme.Hom.opensRange_comp_of_isIso h.isoPullback.hom (pullback.snd a g)
  rw [Scheme.Hom.opensRange_pullbackSnd] at he
  refine Eq.trans ?_ he
  apply SetLike.coe_injective
  exact congrArg (fun f : X ⟶ Y => Set.range f) h.isoPullback_hom_snd.symm

variable {e : A}
local notation "SC" => Spec (CommRingCat.of (closed e))
local notation "SD" => Spec (CommRingCat.of (closed (ι e)))

theorem chart_reduction {q : X ⟶ SA}
    {i : X₀ ⟶ X} {r : X₀ ⟶ SC} (h : IsPullback i r q (cut e))
    {a : SB ⟶ X} [IsOpenImmersion a] (ha : a ≫ q = Spec.algebraMap A B)
    {f : X₀ ⟶ T} {Q : T ⟶ S} {w : SC ⟶ S}
    (p : IsPullback f r Q w) (z : Z ⟶ T) [IsOpenImmersion z]
    (hz : i ⁻¹ᵁ a.opensRange = f ⁻¹ᵁ z.opensRange) :
    ∃ (a₀ : SD ⟶ X₀) (_ : IsOpenImmersion a₀) (u : SD ⟶ Z),
      cut (ι e) ≫ a = a₀ ≫ i ∧ a₀.opensRange = f ⁻¹ᵁ z.opensRange ∧
      a₀ ≫ f = u ≫ z ∧ IsPullback u (cutProjection B e) (z ≫ Q) w := by
  have k := cut_square B e
  rw [← ha] at k
  let a₀ := h.lift (cut (ι e) ≫ a) (cutProjection B e) (by rw [Category.assoc, k.w])
  have h₀ : IsPullback (cut (ι e)) a₀ a i := k.of_bot' h
  let : IsOpenImmersion a₀ := MorphismProperty.of_isPullback h₀ inferInstance
  have he : a₀.opensRange = f ⁻¹ᵁ z.opensRange := (cart_range h₀).trans hz
  have hs : Set.range (a₀ ≫ f) ⊆ Set.range z := by
    rintro _ ⟨x, rfl⟩
    have hx : a₀ x ∈ a₀.opensRange := ⟨x, rfl⟩
    rw [he] at hx
    exact hx
  let u := IsOpenImmersion.lift z (a₀ ≫ f) hs
  have hu : a₀ ≫ f = u ≫ z := (IsOpenImmersion.lift_fac _ _ _).symm
  refine ⟨a₀, inferInstance, u, h₀.w, he, hu, ?_⟩
  have ht := (IsOpenImmersion.isPullback u a₀ z f hu he.symm).paste_vert p
  rwa [show a₀ ≫ r = cutProjection B e from h.lift_snd _ _ _] at ht

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode
