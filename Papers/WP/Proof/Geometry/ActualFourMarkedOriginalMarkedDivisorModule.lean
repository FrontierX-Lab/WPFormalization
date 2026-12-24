import Papers.WP.Proof.Geometry.ActualGlobalSectionConormal
import Papers.WP.Proof.Geometry.Node.OriginalMarkedIdealSheaf

/-! The original module of common vanishing on four sections is the
module of the literal closed union of the original four sections. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.SectionConormal
open WP.Geometry.OriginalMarkedCartier

namespace WP.Geometry.GlobalConormal

private theorem map_eq_zero_of_affineSections {X : Scheme.{0}} {M N : X.Modules}
    (f : M ⟶ N) (h : ∀ U : X.affineOpens, f.app U.1 = 0) : f = 0 := by
  apply Scheme.Modules.hom_ext
  intro U
  ext a
  change f.app U a = 0
  let H : TopCat.Sheaf AddCommGrpCat X := ⟨N.presheaf, N.isSheaf⟩
  let V : {v : X.affineOpens // v.val ≤ U} → X.Opens := fun v ↦ v.val.val
  have hV : U ≤ iSup V := by
    intro x hx
    obtain ⟨v, hv, hxv, hVU⟩ := exists_isAffineOpen_mem_and_subset (U := U) hx
    exact Opens.mem_iSup.mpr ⟨⟨⟨v, hv⟩, hVU⟩, hxv⟩
  apply H.eq_of_locally_eq' V U (fun v ↦ homOfLE v.property) hV
  intro v
  let r := (homOfLE v.property).op
  have hNat := PresheafOfModules.naturality_apply f.val r a
  change f.app (V v) (M.presheaf.map r a) = N.presheaf.map r (f.app U a) at hNat
  change N.presheaf.map r (f.app U a) = N.presheaf.map r 0
  rw [map_zero, ← hNat]
  change f.app v.val.val (M.presheaf.map r a) = 0
  exact ConcreteCategory.congr_hom (h v.val) (M.presheaf.map r a)

open ProjectiveMarkedSmoothing

variable (K : Type) [Field K]

section AnyClosedDivisor

variable {D : Scheme.{0}} (σ : D ⟶ Family K) [IsClosedImmersion σ]
  (hσ : σ.ker = markedIdealData K)

include hσ in
private theorem divisorInclusion_markEvaluation (i : Fin 4) :
    inclusion σ ≫ markEvaluation K i = 0 := by
  apply map_eq_zero_of_affineSections
  intro U
  ext a
  let r : Γ(Family K, U.1) := (inclusion σ).app U.1 a
  change (mark K i).app U.1 r = 0
  have hr : r ∈ Set.range ((inclusion σ).app U.1) := ⟨a, rfl⟩
  rw [inclusion_range σ U, hσ] at hr
  exact (markedIdealData_mem K U r).mp hr i

include hσ in
private theorem markedIdealInclusion_divisorEvaluation :
    markedIdealInclusion K ≫ evaluation σ = 0 := by
  apply map_eq_zero_of_affineSections
  intro U
  ext a
  let r : Γ(Family K, U.1) := (markedIdealInclusion K).app U.1 a
  change σ.app U.1 r = 0
  have hr : r ∈ Set.range ((markedIdealInclusion K).app U.1) := ⟨a, rfl⟩
  rw [markedIdealInclusion_range K U, ← hσ] at hr
  have hr' : r ∈ σ.ker.ideal U := hr
  rwa [Scheme.Hom.ker_apply] at hr'

/-- The closed divisor kernel is the same original module as the kernel
of simultaneous evaluation at all four original markings. -/
def originalMarkedDivisorModuleIso : ideal σ ≅ markedIdealSheaf K where
  hom := markedIdealLift K (inclusion σ) (divisorInclusion_markEvaluation K σ hσ)
  inv := kernel.lift (evaluation σ) (markedIdealInclusion K)
    (markedIdealInclusion_divisorEvaluation K σ hσ)
  hom_inv_id := by
    apply (cancel_mono (inclusion σ)).mp
    rw [Category.assoc, kernel.lift_ι, markedIdealLift_inclusion, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono (markedIdealInclusion K)).mp
    rw [Category.assoc, markedIdealLift_inclusion, kernel.lift_ι, Category.id_comp]

@[reassoc] theorem originalMarkedDivisorModuleIso_inclusion :
    (originalMarkedDivisorModuleIso K σ hσ).hom ≫ markedIdealInclusion K = inclusion σ :=
  markedIdealLift_inclusion K (inclusion σ) (divisorInclusion_markEvaluation K σ hσ)

end AnyClosedDivisor

/-- Taking the actual closed common vanishing scheme recovers the original
four marked ideal module. -/
def originalFourMarkedClosedDivisorModuleIso :
    ideal (markedIdealData K).subschemeι ≅ markedIdealSheaf K :=
  originalMarkedDivisorModuleIso K (markedIdealData K).subschemeι
    (Scheme.IdealSheafData.ker_subschemeι _)

end WP.Geometry.GlobalConormal
