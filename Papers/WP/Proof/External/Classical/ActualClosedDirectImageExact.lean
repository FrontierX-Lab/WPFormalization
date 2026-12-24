import Papers.WP.Proof.External.Classical.ActualNativeDirectImageH1Vanishing

/-! Exact direct images on the additive sheaves of actual closed subschemes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1

namespace WP.NefFoundations.NativeCuts

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

abbrev closedPush : AdditiveSheaves Y ⥤ AdditiveSheaves X :=
  TopCat.Sheaf.pushforward AddCommGrpCat f.base

local notation "G" => closedPush f

theorem closedImage_zero : (closedPush f).PreservesZeroMorphisms := ⟨fun _ _ => rfl⟩

attribute [local instance] closedImage_zero

private theorem inside_lift {I Q : AdditiveSheaves Y} (p : I ⟶ Q)
    (U V : X.Opens) (h : V ≤ U) (t : Q.obj.obj (op (f ⁻¹ᵁ U)))
    (W : Y.Opens) (hw : W ≤ f ⁻¹ᵁ U) (e : f ⁻¹ᵁ V = W)
    (s : I.obj.obj (op W)) (hs : p.hom.app (op W) s = abRes Q hw t) :
    ∃ s, ((G).map p).hom.app (op V) s = abRes ((G).obj Q) h t := by
  subst W
  exact ⟨s, hs⟩

variable [IsClosedImmersion f]

/-- Restrict a local lift to a suitable ambient open. Away from the image
all sections agree because the inverse image is empty. -/
theorem closedImage_epi {I Q : AdditiveSheaves Y} (p : I ⟶ Q) [Epi p] : Epi ((G).map p) := by
  apply (TopCat.Sheaf.isLocallySurjective_iff_epi _).mp
  apply (TopCat.Presheaf.isLocallySurjective_iff _).mpr
  intro U t x hx
  by_cases h : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := h
    obtain ⟨W, hw, hy, s, hs⟩ := local_lift_at p (f ⁻¹ᵁ U) t (x := y) hx
    obtain ⟨A, ha, eq⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp W.isOpen
    let V : X.Opens := U ⊓ ⟨A, ha⟩
    have e : f ⁻¹ᵁ V = W := by
      apply SetLike.coe_injective
      change (f ⁻¹' (U : Set X)) ∩ (f ⁻¹' A) = (W : Set Y)
      rw [eq]
      exact Set.inter_eq_self_of_subset_right hw
    refine ⟨V, inf_le_left, inside_lift f p U V inf_le_left t W hw e s hs, ?_⟩
    exact show y ∈ f ⁻¹ᵁ V from e.symm ▸ hy
  · let V : X.Opens := U ⊓ ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨V, inf_le_left, ⟨0, ?_⟩, hx, h⟩
    change p.hom.app (op (f ⁻¹ᵁ V)) 0 = abRes Q
      (show f ⁻¹ᵁ V ≤ f ⁻¹ᵁ U from fun _ hz => hz.1) t
    apply TopCat.Presheaf.IsSheaf.section_ext Q.property
    intro y hy
    exact (hy.2 ⟨y, rfl⟩).elim

/-- The direct image of the actual short exact sequence remains short exact. -/
theorem closedImage_shortExact (S : ShortComplex (AdditiveSheaves Y)) (h : S.ShortExact) :
    (S.map G).ShortExact := by
  let _ : PreservesLimits G := inferInstanceAs
    (PreservesLimits (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base))
  let _ := h.mono_f
  let _ := h.epi_g
  exact
    { exact := h.exact.map_of_mono_of_preservesKernel G h.mono_f inferInstance,
      mono_f := inferInstanceAs (Mono ((G).map S.f)), epi_g := closedImage_epi f S.g }

end WP.NefFoundations.NativeCuts
