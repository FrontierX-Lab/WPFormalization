import Mathlib.RingTheory.Flat.Equalizer

/-! An actual two-term coefficient map with flat target and projective
cokernel keeps its kernel under arbitrary scalar extension. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open TensorProduct
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves

variable {R K D₀ D₁ : Type} [CommRing R] [CommRing K] [Algebra R K]
  [AddCommGroup D₀] [AddCommGroup D₁] [Module R D₀] [Module R D₁]
  (d : D₀ →ₗ[R] D₁)

private theorem actualRange_flat_of_projectiveCokernel [Module.Flat R D₁]
    [Module.Projective R (D₁ ⧸ d.range)] : Module.Flat R d.range := by
  let q := d.range.mkQ
  obtain ⟨s, hs⟩ := Module.projective_lifting_property q LinearMap.id d.range.mkQ_surjective
  let k := (LinearMap.id : D₁ →ₗ[R] D₁) - s.comp q
  have hk (x : D₁) : k x ∈ d.range := by
    have h : q (s (q x)) = q x := LinearMap.congr_fun hs (q x)
    rw [← Submodule.Quotient.mk_eq_zero]
    change q (x - s (q x)) = 0
    rw [map_sub, h, sub_self]
  let r := k.codRestrict d.range hk
  have hr : r.comp d.range.subtype = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change (x : D₁) - s (q x) = x
    rw [show q x = 0 from (Submodule.Quotient.mk_eq_zero _).mpr x.property, map_zero, sub_zero]
  exact Module.Flat.of_retract d.range.subtype r hr

set_option maxHeartbeats 800000 in
-- Compare the two tensor maps through the original inclusion of the range.
private theorem actualTensorRangeRestrict_ker_eq (K : Type) [CommRing K] [Algebra R K]
    [Module.Projective R (D₁ ⧸ d.range)] (z : K ⊗[R] D₀) :
    (d.lTensor K) z = 0 ↔ (d.rangeRestrict.lTensor K) z = 0 := by
  let i := d.range.subtype
  let q := d.range.mkQ
  have h : Function.Exact i q := LinearMap.exact_subtype_mkQ d.range
  have hi := LinearMap.lTensor_injective_of_exact_of_flat q d.range.mkQ_surjective i
    d.range.injective_subtype h K
  change (d.lTensor K) z = 0 ↔ _
  have hE : d = i.comp d.rangeRestrict := by
    apply LinearMap.ext
    intro x
    rfl
  have hComp : (d.lTensor K) z = (i.lTensor K) ((d.rangeRestrict.lTensor K) z) := calc
    _ = ((i.comp d.rangeRestrict).lTensor K) z :=
      congrArg (fun f : D₀ →ₗ[R] D₁ => f.lTensor K z) hE
    _ = _ := LinearMap.lTensor_comp_apply K i d.rangeRestrict z
  rw [hComp]
  exact ⟨fun hz => hi (hz.trans ((i.lTensor K).map_zero).symm), fun hz => by rw [hz, map_zero]⟩

/-- Tensoring the actual kernel over the original affine ground computes
exactly the new kernel, including for nonflat scalar extensions. -/
def actualTensorKernelEquiv_of_projectiveCokernel [Module.Flat R D₁]
    [Module.Projective R (D₁ ⧸ d.range)] :
    K ⊗[R] d.ker ≃ₗ[K] (AlgebraTensorModule.lTensor K K d).ker := by
  let : Module.Flat R d.range := actualRange_flat_of_projectiveCokernel d
  have hker : d.rangeRestrict.ker = d.ker := by
    ext x
    change (d.rangeRestrict x = 0) ↔ d x = 0
    exact ⟨congrArg Subtype.val, fun h => by apply Subtype.ext; exact h⟩
  have hEx : Function.Exact d.ker.subtype d.rangeRestrict := by
    rw [← hker]
    exact LinearMap.exact_subtype_ker_map _
  let q := AlgebraTensorModule.lTensor K K d.ker.subtype
  have hq (z : K ⊗[R] d.ker) : q z ∈ (AlgebraTensorModule.lTensor K K d).ker := by
    change (d.lTensor K) ((d.ker.subtype.lTensor K) z) = 0
    apply (actualTensorRangeRestrict_ker_eq d K _).mpr
    exact (lTensor_exact K hEx d.surjective_rangeRestrict
      ((d.ker.subtype.lTensor K) z)).mpr ⟨z, rfl⟩
  let e := q.codRestrict _ hq
  apply LinearEquiv.ofBijective e
  constructor
  · intro x y h
    exact LinearMap.lTensor_injective_of_exact_of_flat d.rangeRestrict d.surjective_rangeRestrict
      d.ker.subtype d.ker.injective_subtype hEx K (congrArg Subtype.val h)
  · intro x
    have hx : (d.lTensor K) x.val = 0 := x.property
    have hx' := (actualTensorRangeRestrict_ker_eq d K x.val).mp hx
    obtain ⟨y, hy⟩ := (lTensor_exact K hEx d.surjective_rangeRestrict x.val).mp hx'
    exact ⟨y, Subtype.ext hy⟩

end WP.AlgebraicGeometry.MarkedCurves
