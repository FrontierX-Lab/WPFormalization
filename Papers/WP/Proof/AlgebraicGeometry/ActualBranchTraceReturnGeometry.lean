import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTraceLocalizedImage
/-! Returning smoothness and nodes from semilocal normalization calculations. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    [Algebra D B] [Algebra E C] (i : D →ₐ[K] E)
    (M : Submonoid D) [IsLocalization M B] [IsLocalization (M.map i.toRingHom) C]
    (j : B →ₐ[K] C) (he : ∀ d, j (algebraMap D B d) = algebraMap E C (i d))

variable [IsScalarTower K D B] [IsScalarTower K E C]
    (hi : Injective i) (hf : i.toRingHom.Finite)
    [SmoothOfRelativeDimension 1 (Spec.algebraMap K E)]

include M he hi hf

theorem return_smooth (hj : Bijective j) (v : B →ₐ[K] K) :
    SmoothAt (Spec.algebraMap K D) (rational (v.comp (IsScalarTower.toAlgHom K D B))) := by
  let e := AlgEquiv.ofBijective j hj
  let w := (v.comp e.symm.toAlgHom).comp (IsScalarTower.toAlgHom K E C)
  apply smooth_open i _ w hi hf
  · intro d
    change v (e.symm (algebraMap E C (i d))) = v (algebraMap D B d)
    rw [← he]
    exact congrArg v (e.symm_apply_apply _)
  intro c
  obtain ⟨a,d,hd⟩ := local_image i M j he (hj.surjective (algebraMap E C c))
  exact ⟨a.val,d,((IsLocalization.map_units B a).map v).ne_zero,hd⟩

theorem return_nodes [IsNoetherianRing D] [Algebra.FiniteType K E]
    {σ : Type} [Finite σ] (v : σ → B →ₐ[K] K) (w : σ × Bool → C →ₐ[K] K)
    (hv : Injective v) (hw : Injective w) (hvw : ∀ p b, w p (j b) = v p.1 b)
    (h : ∀ c : C, (∀ z, w (z,true) c = w (z,false) c) → ∃ b, j b = c)
    (z : σ) : Nonempty (NodeNeighbourhood (Spec.algebraMap K D)
      (rational ((v z).comp (IsScalarTower.toAlgHom K D B)))) := by
  let u := fun y => (v y).comp (IsScalarTower.toAlgHom K D B)
  let t := fun y => (w y).comp (IsScalarTower.toAlgHom K E C)
  apply pair_geometry i u t hi hf _ _ _ _ z
  · intro x y hxy
    apply hv
    apply AlgHom.coe_ringHom_injective
    exact IsLocalization.ringHom_ext M (congrArg AlgHom.toRingHom hxy)
  · intro x y hxy
    apply hw
    apply AlgHom.coe_ringHom_injective
    exact IsLocalization.ringHom_ext (M.map i.toRingHom) (congrArg AlgHom.toRingHom hxy)
  · intro p d
    change w p (algebraMap E C (i d)) = v p.1 (algebraMap D B d)
    rw [← he,hvw]
  · intro c hc
    obtain ⟨a,d,hd⟩ := local_image i M j he (h (algebraMap E C c) hc)
    exact ⟨a.val,d,fun y => ((IsLocalization.map_units B a).map (v y)).ne_zero,hd⟩

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace
