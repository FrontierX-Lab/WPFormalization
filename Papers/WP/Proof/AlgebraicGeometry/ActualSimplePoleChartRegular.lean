import Papers.WP.Proof.AlgebraicGeometry.ActualForgetOnlyMarkCanonicalSimplePole

/-! On an affine open meeting the marking, a section which is invertible
off that marking is a nonzerodivisor. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory TopologicalSpace
open WP.AlgebraicGeometry WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves

namespace ActualMarkSimplePole

variable {S X Y : Scheme.{0}} {σ : S ⟶ X} [IsClosedImmersion σ]

private abbrev res {U V : X.Opens} (h : V ≤ U) := openCoefficientRestriction (X := X) h

private theorem res_res {U V W : X.Opens} (k : W ≤ V) (h : V ≤ U)
    (z : Γ(X, U)) : res k (res h z) = res (k.trans h) z := by
  unfold res
  rw [← RingHom.comp_apply, ← openCoefficientRestriction_trans]

private theorem inj {U : X.Opens} (hU : IsAffineOpen U)
    (z : Γ(X, U)) (hz : IsLeftRegular z) :
    Function.Injective (res (X.basicOpen_le z)) := by
  let _ := (res (X.basicOpen_le z)).toAlgebra
  let _ : IsLocalization.Away z Γ(X, X.basicOpen z) :=
    hU.isLocalization_of_eq_basicOpen z (homOfLE (X.basicOpen_le z)) rfl
  apply IsLocalization.injective (M := Submonoid.powers z) Γ(X, X.basicOpen z)
  rintro _ ⟨n,rfl⟩
  exact pow_mem (isRegular_iff_mem_nonZeroDivisors.mp
    ⟨hz,hz.right_of_commute (fun _ => Commute.all _ _)⟩) n

variable {W : X.Opens} (s : ActualMarkSimplePole σ W)
    (j : Y ⟶ X) [IsOpenImmersion j] [IsAffineHom j]

include s in
private theorem nonzero (b : Γ(Y, ⊤)) (hb : j ⁻¹ᵁ actualSectionComplement σ ≤ Y.basicOpen b) :
    IsLeftRegular b := by
  let U := j ⁻¹ᵁ s.U.val
  have hU : IsAffineOpen U := s.U.property.preimage j
  let t := j.app s.U.val s.t
  have ht : IsLeftRegular t := by
    let _ := (j.app s.U.val).hom.toAlgebra
    have hj : (j.app s.U.val).hom.Flat := by
      rw [j.app_eq_appLE]
      exact j.flat_appLE s.U.property hU le_rfl
    let _ : Module.Flat Γ(X, s.U.val) Γ(Y, U) := hj
    have h : IsSMulRegular Γ(Y, U) s.t :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors (isRegular_iff_mem_nonZeroDivisors.mp s.regular)
    intro x y hxy
    exact h (show s.t • x = s.t • y from hxy)
  have h : Y.basicOpen t ≤ Y.basicOpen b := by
    rw [show Y.basicOpen t = j ⁻¹ᵁ X.basicOpen s.t from (Scheme.preimage_basicOpen _ _).symm,
      s.basic]
    exact (j.preimage_mono inf_le_right).trans hb
  have hc : ⊤ ≤ U ⊔ Y.basicOpen b := by
    intro y _
    by_cases hy : j y ∈ Set.range σ
    · exact Or.inl (s.covers hy)
    · exact Or.inr (hb (show y ∈ j ⁻¹ᵁ actualSectionComplement σ from hy))
  intro x y hxy
  let k := Y.basicOpen_le b
  have he : res k x = res k y := by
    have hu : IsUnit (res k b) := Y.toRingedSpace.isUnit_res_basicOpen b
    apply hu.mul_right_inj.mp
    rw [← map_mul, ← map_mul]
    exact congrArg (res k) hxy
  apply Y.sheaf.eq_of_locally_eq₂ (homOfLE le_top) (homOfLE k) hc
  · apply inj hU t ht
    have hv := congrArg (res h) he
    rw [res_res,res_res] at hv
    change res (Y.basicOpen_le t) (res le_top x) = res (Y.basicOpen_le t) (res le_top y)
    rw [res_res,res_res]
    exact hv
  · exact he

include s in
/-- A coordinate cutting out only the actual marking is regular on an arbitrary
affine chart of the original curve, also over nonreduced bases. -/
theorem regular_of_open {B : Type} [CommRing B] (v : Spec (CommRingCat.of B) ⟶ X)
    [IsOpenImmersion v] [IsAffineHom v] (b : B)
    (hb : v ⁻¹ᵁ actualSectionComplement σ ≤ PrimeSpectrum.basicOpen b) :
    IsLeftRegular b := by
  let e := Scheme.ΓSpecIso (CommRingCat.of B)
  have h := nonzero s v (e.inv b) (by rw [basicOpen_eq_of_affine]; exact hb)
  intro x y hxy
  apply (ConcreteCategory.bijective_of_isIso e.inv).1
  apply h
  change e.inv b * e.inv x = e.inv b * e.inv y
  rw [← map_mul,← map_mul]
  exact congrArg e.inv hxy

end ActualMarkSimplePole

end WP.AlgebraicGeometry.MarkedCurves
