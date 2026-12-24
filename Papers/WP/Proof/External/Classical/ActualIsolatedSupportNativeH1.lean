import Papers.WP.Proof.AlgebraicGeometry.AffineDerivedH1Vanishing
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Native H¹ vanishes for sheaves with isolated support

Refine local lifts by one open at each point. On every overlap between
different indices the kernel has zero sections, so the lifts glue without
correction terms. This argument does not require a reduced support scheme.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1

namespace WP.NefFoundations.NativeCuts

variable {X : TopCat.{0}}

/-- A cover indexed by points, with pairwise overlaps away from the kernel
support, detects global lifts of a locally surjective sheaf map. -/
theorem surjective_of_isolated_kernel (S : ShortComplex (AdditiveSheaves X))
    (h : S.ShortExact) (V : X → Opens X) (hv : ∀ x : X, x ∈ V x)
    (h₀ : ∀ x y : X, x ≠ y → ∀ W : Opens X, W ≤ V x ⊓ V y →
      Subsingleton (S.X₁.obj.obj (op W))) :
    Function.Surjective (S.g.hom.app (op ⊤)) := by
  classical
  intro q
  have hp := (TopCat.Sheaf.isLocallySurjective_iff_epi S.g).mpr h.epi_g
  have localLift (x : X) : ∃ U : Opens X, x ∈ U ∧ U ≤ V x ∧
      ∃ t : S.X₂.obj.obj (op U), S.g.hom.app (op U) t = abRes S.X₃ le_top q := by
    obtain ⟨W, hW, ⟨t, ht⟩, hx⟩ :=
      (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp hp ⊤ q x (by trivial)
    refine ⟨W ⊓ V x, ⟨hx, hv x⟩, inf_le_right, abRes S.X₂ inf_le_left t, ?_⟩
    rw [app_abRes]
    change S.g.hom.app (op W) t = abRes S.X₃ hW q at ht
    rw [ht, abRes_abRes]
  choose U hx hu t ht using localLift
  have hc : TopCat.Presheaf.IsCompatible S.X₂.obj U t := by
    intro x y
    by_cases he : x = y
    · subst y
      exact congrArg (fun f => S.X₂.obj.map f (t x)) (Subsingleton.elim _ _)
    change abRes S.X₂ inf_le_left (t x) = abRes S.X₂ inf_le_right (t y)
    apply sub_eq_zero.mp
    have hz : S.g.hom.app (op (U x ⊓ U y))
        (abRes S.X₂ inf_le_left (t x) - abRes S.X₂ inf_le_right (t y)) = 0 := by
      rw [map_sub, app_abRes, app_abRes, ht, ht, abRes_abRes, abRes_abRes, sub_self]
    obtain ⟨w, hw⟩ := exists_kernel_section S h _ _ hz
    let _ := h₀ x y he _ (inf_le_inf (hu x) (hu y))
    exact hw.symm.trans ((congrArg (S.f.hom.app _) (Subsingleton.elim w 0)).trans (map_zero _))
  have hcover : (⊤ : Opens X) ≤ iSup U := fun x _ => Opens.mem_iSup.mpr ⟨x, hx x⟩
  obtain ⟨z, hz, _⟩ := TopCat.Sheaf.existsUnique_gluing' S.X₂
    U ⊤ (fun _ => homOfLE le_top) hcover t hc
  change ∀ x, abRes S.X₂ le_top z = t x at hz
  refine ⟨z, ?_⟩
  apply TopCat.Presheaf.IsSheaf.section_ext S.X₃.property
  intro x _
  refine ⟨U x, le_top, hx x, ?_⟩
  change abRes S.X₃ _ (S.g.hom.app _ z) = abRes S.X₃ _ q
  rw [← app_abRes, hz x, ht x]

/-- The injective presentation of a sheaf with isolated support has no
obstruction to a global lift, hence its actual Ext-defined H¹ vanishes. -/
theorem isolated_nativeH1_zero [HasExt.{0} (AdditiveSheaves X)]
    (F : AdditiveSheaves X) (V : X → Opens X) (hv : ∀ x : X, x ∈ V x)
    (h₀ : ∀ x y : X, x ≠ y → ∀ W : Opens X, W ≤ V x ⊓ V y →
      Subsingleton (F.obj.obj (op W))) : Subsingleton (F.H 1) := by
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))
  have h : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  exact subsingleton_H1_of_global_surjective S h (surjective_of_isolated_kernel S h V hv h₀)

end WP.NefFoundations.NativeCuts
