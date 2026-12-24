import Papers.WP.Proof.AlgebraicGeometry.ActualCartierIdealLocalBaseChange
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-! Local effective Cartier equations on actual affine opens provide
the regular-principal cover in the canonical ideal comparison. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.OriginalMarkedCartier

namespace WP.AlgebraicGeometry.MarkedCurves

/-- The actual affine-open coordinate map represents the original
regular generator in the top sections of the open subscheme. -/
theorem actualCartierEquation_on_open {X : Scheme.{0}} (I : X.IdealSheafData)
    (U : X.affineOpens) (r : Γ(X, U.val))
    (hr : I.ideal U = Ideal.span {r}) (hReg : r ∈ nonZeroDivisorsRight Γ(X, U.val)) :
    ∃ q : Γ(U.val.toScheme, ⊤),
      (I.comap U.val.ι).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {q} ∧ IsRegular q := by
  let j := U.val.ι
  let W : U.val.toScheme.affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let V : X.affineOpens := ⟨j ''ᵁ W, W.property.image_of_isOpenImmersion j⟩
  have hV : V = U := Subtype.ext ((j.image_top_eq_opensRange).trans U.val.opensRange_ι)
  have hP : ∃ z : Γ(X, V.val), I.ideal V = Ideal.span {z} ∧
      z ∈ nonZeroDivisorsRight Γ(X, V.val) := by
    rw [hV]
    exact ⟨r,hr,hReg⟩
  obtain ⟨z,hz,hzReg⟩ := hP
  let e := (j.appIso (⊤ : U.val.toScheme.Opens)).symm.commRingCatIsoToRingEquiv
  let q := e.symm z
  refine ⟨q,?_,?_⟩
  · rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (I.ideal V).comap e.toRingHom = _
    rw [hz]
    exact span_comap_equiv e z
  · have hRight : IsRightRegular q := isRightRegular_iff_mem_nonZeroDivisorsRight.mpr (by
      intro b hb
      apply e.injective
      rw [map_zero]
      apply hzReg (e b)
      rw [← e.apply_symm_apply z, ← map_mul, hb, map_zero])
    exact ⟨hRight.left_of_commute (fun _ => Commute.all _ _), hRight⟩

private theorem openAffine_regularity {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y]
    (f : Y ⟶ X) [IsOpenImmersion f] (r : Γ(X, ⊤)) (hr : IsRegular r) :
    IsRegular (f.appTop r) := by
  let R := Γ(X, ⊤)
  let A := Γ(Y, ⊤)
  let : Algebra R A := f.appTop.hom.toAlgebra
  have hF : f.appTop.hom.Flat := HasRingHomProperty.appTop (P := @Flat) f (inferInstance : Flat f)
  let : Module.Flat R A := hF
  have h : IsSMulRegular A r :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors (isRegular_iff_mem_nonZeroDivisors.mp hr)
  have hL : IsLeftRegular (f.appTop r) := by
    intro y z hyz
    exact h (show r • y = r • z from hyz)
  exact ⟨hL,hL.right_of_commute (fun _ => Commute.all _ _)⟩

set_option maxHeartbeats 1200000 in
-- Refinement uses the actual image of the regular generator on the smaller affine open.
/-- The canonical comparison for regular Cartier closed immersions is
invertible from their actual local equations and the literal Cartesian
ideal equality. -/
theorem cartierBeta_isIso_of_regular_local_equations
    {B X D Y : Scheme.{0}} (σ : B ⟶ X) (τ : D ⟶ Y) (f : Y ⟶ X) (g : D ⟶ B)
    [IsClosedImmersion σ] [IsClosedImmersion τ] (h : τ ≫ f = g ≫ σ)
    (hComap : τ.ker = σ.ker.comap f)
    (hSource : ∀ x : X, ∃ (U : X.affineOpens) (r : Γ(X, U.val)),
      x ∈ U.val ∧ σ.ker.ideal U = Ideal.span {r} ∧ r ∈ nonZeroDivisorsRight Γ(X, U.val))
    (hTarget : ∀ y : Y, ∃ (V : Y.affineOpens) (s : Γ(Y, V.val)),
      y ∈ V.val ∧ τ.ker.ideal V = Ideal.span {s} ∧ s ∈ nonZeroDivisorsRight Γ(Y, V.val)) :
    IsIso (beta σ τ f g h) := by
  apply cartierBeta_isIso_of_affine_cover σ τ f g h hComap
  intro y
  obtain ⟨U,r,hU,hr,hrReg⟩ := hSource (f y)
  obtain ⟨V,s,hV,hs,hsReg⟩ := hTarget y
  obtain ⟨a,ha,haReg⟩ := actualCartierEquation_on_open σ.ker U r hr hrReg
  obtain ⟨b,hb,hbReg⟩ := actualCartierEquation_on_open τ.ker V s hs hsReg
  let W₀ := V.val ⊓ f ⁻¹ᵁ U.val
  have hY : y ∈ W₀ := ⟨hV,hU⟩
  obtain ⟨_,⟨W,hW,rfl⟩,hy,hW0⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open hY W₀.2
  let W' : Y.Opens := W
  let : IsAffine W'.toScheme := hW
  let : IsAffine V.val.toScheme := V.property
  let w := Y.homOfLE (le_trans hW0 inf_le_left)
  have hw : w ≫ V.val.ι = W'.ι := Scheme.homOfLE_ι _ _
  have hEq := affinePrincipalIdeal_comap_top w (τ.ker.comap V.val.ι) b hb
  rw [← Scheme.IdealSheafData.comap_comp, hw] at hEq
  exact ⟨U,⟨W,hW⟩,hy,le_trans hW0 inf_le_right,
    a,w.appTop b,ha,haReg,hEq,openAffine_regularity w b hbReg⟩

end WP.AlgebraicGeometry.MarkedCurves
