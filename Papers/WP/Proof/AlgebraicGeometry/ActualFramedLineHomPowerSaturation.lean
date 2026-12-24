import Papers.WP.Proof.AlgebraicGeometry.ActualFiniteSectionVanishingSaturation
import Papers.WP.Proof.AlgebraicGeometry.ActualSingleFrameCoefficientDetection

/-! Composing with a genuine section with a zero forces morphisms
from high powers of an actual line to a fixed finite section space
to vanish on the original integral curve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.ModuleHomSheaf.UnitPullback

namespace WP.AlgebraicGeometry.MarkedCurves

variable {K : Type} [Field K] {X : Scheme.{0}} [IsIntegral X] [IsNoetherian X]
  (q : X ⟶ Spec (CommRingCat.of K)) (W : X.Opens) [Nonempty W] (hW : IsAffineOpen W)

private abbrev unit (X : Scheme.{0}) := SheafOfModules.unit X.ringCatSheaf
private abbrev openUnit (U : X.Opens) := SheafOfModules.unit (X.ringCatSheaf.over U)
private abbrev G (M : X.Modules) := ((affineGroundModuleSheafFunctor q).obj M).obj.obj (op ⊤)

set_option maxHeartbeats 1900000 in
-- A fixed original affine frame tests every composed section against the principal powers.
include hW in
/-- A family of actual sections whose coefficient on a chosen
original affine frame is the power of a fixed nonzero nonunit
forces eventual vanishing of the true line morphisms into a finite
global section space. -/
theorem exists_actualFramedLineHomPowerSaturation
    (L : ℕ → X.Modules) (M : X.Modules) [Module.Finite K (G q M)]
    (b : M.over W ≅ openUnit W) (a : ∀ d, (L d).over W ≅ openUnit W)
    (c : Γ(X, W)) (hc : c ≠ 0) (hUnit : ¬ IsUnit c)
    (s : ∀ d, unit X ⟶ L d)
    (hPow : ∀ d, actualOpenFrameSections (a d) le_rfl
      (Scheme.Modules.Hom.app (s d) W (1 : Γ(X, W))) = c ^ d)
    {ι : Type} (P : ι → X.Opens) (hP : iSup P = ⊤)
    (B : ∀ i, unit (P i).toScheme ≅ (Scheme.Modules.pullback (P i).ι).obj M)
    (A : ∀ d i, unit (P i).toScheme ≅ (Scheme.Modules.pullback (P i).ι).obj (L d)) :
    ∃ m : ℕ, ∀ d : ℕ, m ≤ d → Subsingleton (L d ⟶ M) := by
  let _ : IsNoetherianRing Γ(X, W) := IsLocallyNoetherian.component_noetherian ⟨W, hW⟩
  let _ : NoetherianSpace ↥W.toScheme :=
    W.ι.isOpenEmbedding.isEmbedding.isInducing.noetherianSpace
  let _ : QuasiCompact W.ι :=
    ⟨fun _ _ _ ↦ NoetherianSpace.isCompact _⟩
  let := (affineGroundConstants q W).hom.toAlgebra
  let e := actualSingleFrameGlobalSectionCoefficient W q b
  have hDense : Dense (W : Set X) := W.isOpen.dense (Set.nonempty_coe_sort.mp ‹Nonempty W›)
  have he : Function.Injective e := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    let t := (actualGlobalUnitSectionEquiv M).symm x
    have ht : actualGlobalUnitSectionEquiv M t = x :=
      (actualGlobalUnitSectionEquiv M).apply_symm_apply x
    have hz : actualSingleFrameMorphismCoefficient (M := unit X) W
        (Iso.refl (openUnit W)) b t = 0 := by
      change actualOpenFrameSections b le_rfl (Scheme.Modules.Hom.app t W (1 : Γ(X, W))) = 0
      rw [← actualSingleFrameGlobalSectionCoefficient_unitSection W q b t, ht]
      exact hx
    have h := actualSingleFrameMorphism_eq_zero_of_coefficient_zero (M := unit X) W hDense
      (Iso.refl (openUnit W)) b P hP (fun i => (unitPullbackIso (P i).ι).symm) B t hz
    rw [← ht, h]
    rfl
  let I := Ideal.span {c}
  have hI : I ≠ ⊤ := by
    intro h
    exact hUnit (Ideal.span_singleton_eq_top.mp h)
  obtain ⟨m, hm⟩ := exists_actualFiniteSectionVanishingSaturation e he I hI
  refine ⟨m, fun d hd => ⟨fun φ ψ => ?_⟩⟩
  suffices hz : ∀ f : L d ⟶ M, f = 0 from (hz φ).trans (hz ψ).symm
  intro f
  let u := actualGlobalUnitSectionEquiv M (s d ≫ f)
  let r := actualSingleFrameMorphismCoefficient W (a d) b f
  have hr : e u = c ^ d * r := by
    change actualSingleFrameGlobalSectionCoefficient W q b
      (actualGlobalUnitSectionEquiv M (s d ≫ f)) = _
    rw [actualSingleFrameGlobalSectionCoefficient_unitSection,
      actualSingleFrameMorphismCoefficient_comp W (a d) b (s d) f, hPow]
  have hmem : e u ∈ I ^ d := by
    rw [hr, show I = Ideal.span {c} from rfl, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton]
    exact dvd_mul_right _ _
  have hz := hm d hd u hmem
  have hProd : c ^ d * r = 0 := by rw [← hr, hz, map_zero]
  have hr0 := (mul_eq_zero.mp hProd).resolve_left (pow_ne_zero _ hc)
  exact actualSingleFrameMorphism_eq_zero_of_coefficient_zero W hDense
    (a d) b P hP (A d) B f hr0

end WP.AlgebraicGeometry.MarkedCurves
