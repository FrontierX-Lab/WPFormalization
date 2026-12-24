import Papers.WP.Proof.AlgebraicGeometry.ActualFourMarkedProjectiveLocus

/-! Each ordered affine chart meets the locus represented by the projective family. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open WP.Geometry.ComponentStability WP.Geometry.Prestable WP.Geometry.NonzeroProjectiveLine
open WP.Geometry.ProjectiveNodeComponents WP.Geometry.ProjectiveLineSpecialPoints
open WP.Geometry WP.Geometry.ThreePatchBase WP.AlgebraicGeometry.MarkedCurves
open scoped WP.Geometry.ThreePatchBase WP.Geometry.NonzeroProjectiveLine

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart

local notation "model" => globalFourMarkedStableFamily ℂ
local notation "axis" => lineStructureMorphism ℂ
local notation "inclusion" => openPatch ℂ 0
local notation "base" => inclusion ≫ axis



open SmoothParameterChanges
local notation "P" => Patch ℂ
local notation "k" => Spec (CommRingCat.of ℂ)
local notation "X" => (Polynomial.X : Polynomial ℂ)

private theorem exists_smooth_point (π : Equiv.Perm (Fin 4)) :
    ∃ z : k ⟶ P, ActualMarkedIrreducibleFibres (cartesianStableFamily (affineChart π) z) := by
  let ρ := Polynomial.evalRingHom (2 : ℂ)
  have hρ : GeneralFieldFibre.scalarValue ℂ ℂ ρ ≠ 1 := by
    norm_num [GeneralFieldFibre.scalarValue, ρ]
  let z := GeneralMarkedFibre.openPoint ℂ ℂ ρ hρ
  have he : coeff z = ρ := by
    have hp := coeff_map z
    unfold z at hp
    rw [GeneralMarkedFibre.openPoint_embedding] at hp
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hp)
  have hu : IsUnit (coeff z X) := by
    rw [he, isUnit_iff_ne_zero]
    change Polynomial.eval (2 : ℂ) Polynomial.X ≠ 0
    rw [Polynomial.eval_X]
    norm_num
  let I : Ideal ℂ := ⊥
  let t := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  have ht : IsUnit (coeff (t ≫ z) X) := by
    unfold t
    rw [coeff_comp]
    exact hu.map (Ideal.Quotient.mk I)
  exact ⟨z,irreducible_of_unit π I (by simp [I]) _ (t ≫ z) ht
    ((cartesianStableFamilyComposition z t).hom.app (affineChart π))⟩

variable (π : Equiv.Perm (Fin 4)) {Y : Over (pullback (base) axis)}
    (e : (actualStableChartComparison (base) axis (affineChart π) model).obj.RepresentableBy Y)

include e in
theorem meets_projective : Nonempty ↥Y.left := by
  obtain ⟨z,hz⟩ := exists_smooth_point π
  obtain ⟨a,ha,b⟩ := irreducible_lift (z ≫ base) _ hz (labelPermutation 0)
  obtain ⟨u,_⟩ := (on_patch e 0 z _).mpr ⟨ha,b⟩
  exact ⟨u (IsLocalRing.closedPoint ℂ)⟩

private theorem patch_surjective {T : Scheme.{0}} [Nonempty ↥T] (f : T ⟶ P)
    [IsOpenImmersion f] [IsClosedImmersion f] : Surjective f := by
  let _ : IsIntegral (projectiveLine ℂ) := ProjectiveLineGeometry.projectiveLine_integral ℂ
  have hd : Dense (Set.range ⇑(f ≫ inclusion)) :=
    (f ≫ inclusion).isOpenMap.isOpen_range.dense (Set.range_nonempty _)
  have ht : Dense (Set.range ⇑f) := by
    apply (hd.preimage (inclusion).isOpenMap).mono
    rintro x ⟨y,hy⟩
    exact ⟨y,(inclusion).isOpenEmbedding.injective hy⟩
  exact ⟨Set.range_eq_univ.mp (f.isClosedEmbedding.isClosed_range.closure_eq.symm.trans
    ht.closure_eq)⟩

theorem projective_on_affine :
    ∃ Y : Over (pullback (base) axis),
      Nonempty ((actualStableChartComparison (base) axis (affineChart π) model).obj.RepresentableBy
        Y) ∧ IsIso (Y.hom ≫ pullback.fst (base) axis) := by
  obtain ⟨W,⟨d⟩,ho,hc⟩ := projective_open_closed (base) (affineChart π)
  let _ := meets_projective π d
  exact ⟨W,⟨d⟩,(isIso_iff_isOpenImmersion_and_surjective _).mpr ⟨ho,patch_surjective _⟩⟩

end WP.AlgebraicGeometry.MarkedCurves.FourChart
