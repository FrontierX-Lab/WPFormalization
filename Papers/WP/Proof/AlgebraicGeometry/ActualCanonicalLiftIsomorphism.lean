import Papers.WP.Proof.AlgebraicGeometry.ActualCanonicalLiftReciprocalIso

/-! A finite marked comparison with the retained ideal dual Proj is
an isomorphism when its contraction preserves the structure sheaf. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.AlgebraicGeometry

namespace WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift

variable {S X Y : Scheme.{0}} [IsLocallyNoetherian Y]
    [IsAffineHom (pullback.diagonal (terminal.from Y))]
    {σ : S ⟶ X} [IsClosedImmersion σ] {c : X ⟶ Y} [IsClosedImmersion (σ ≫ c)]
    (L : ActualMarkedIdealDualLift σ c)

private theorem away {D E T : Scheme.{0}} (f : D ⟶ E) [IsFinite f] (g : E ⟶ T)
    (U : T.Opens) (hg : IsIso (pullback.snd g U.ι))
    (hc : ∀ W : T.Opens, IsIso ((f ≫ g).app W)) :
    IsIso (f ∣_ g ⁻¹ᵁ U) := by
  have he : IsIso (g ∣_ U.ι.opensRange) :=
    (MorphismProperty.arrow_mk_iso_iff (.isomorphisms _) (morphismRestrictOpensRange g U.ι)).mpr hg
  rw [Scheme.Opens.opensRange_ι] at he
  let _ : IsFinite ((f ≫ g) ∣_ U) := by rw [morphismRestrict_comp]; infer_instance
  have h : IsIso ((f ≫ g) ∣_ U) := by
    apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms Scheme)
    intro z
    obtain ⟨V,hV,hz,_⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top z)
    refine ⟨V,hz,(isIso_morphismRestrict_iff_isIso_app ((f ≫ g) ∣_ U) hV).mpr ?_⟩
    rw [morphismRestrict_app]
    let _ := hc (U.ι ''ᵁ V)
    infer_instance
  rw [morphismRestrict_comp] at h
  exact IsIso.of_isIso_comp_right _ (g ∣_ U)

/-- A finite marked lift is an isomorphism over the whole retained curve,
including points outside the chosen affine chart. -/
theorem isIso_of_finite [X.IsSeparated] [IsFinite L.hom]
    (hc : ∀ U : Y.Opens, IsIso (c.app U)) : IsIso L.hom := by
  let π := actualIdealDualRelativeProj_toBase (σ ≫ c).ker
  let V := markingSupportComplement (σ ≫ c).ker
  let _ : IsIso (c.app L.B.val) := hc _
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := .isomorphisms Scheme)
  intro x
  by_cases hx : π x ∈ L.B.val
  · rcases L.two_charts (show x ∈ π ⁻¹ᵁ L.B.val from hx) with h | h
    · exact ⟨_,h,L.coefficientOpen_iso⟩
    · exact ⟨_,h,L.reciprocalOpen_iso⟩
  · have h : π x ∈ V := by
      change π x ∉ ((σ ≫ c).ker.support : Set Y)
      rw [Scheme.Hom.support_ker, (σ ≫ c).isClosedEmbedding.isClosed_range.closure_eq]
      rintro ⟨y,hy⟩
      have ht : y ∈ (σ ≫ c) ⁻¹ᵁ L.B.val := by rw [L.covers]; exact trivial
      exact hx (hy ▸ (show (σ ≫ c) y ∈ L.B.val from ht))
    refine ⟨π ⁻¹ᵁ V,h,away L.hom π V (actualIdealDualRelativeProj_offSupport_isIso _) ?_⟩
    rw [show L.hom ≫ π = c from L.contracts]
    exact hc

end WP.AlgebraicGeometry.MarkedCurves.ActualMarkedIdealDualLift
