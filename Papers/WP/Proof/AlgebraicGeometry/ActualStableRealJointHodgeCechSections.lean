import Papers.WP.Proof.AlgebraicGeometry.ActualNativeStructureH1AffineFlatChange

/-! Flat base change on representatives of native first cohomology. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct
open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.CurveGenus WP.AlgebraicGeometry.AffineH1

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge

universe u
variable {K L : Type u} [CommRing K] [CommRing L] [Algebra K L]

private theorem flat_tensor_mk [Module.Flat K L]
    {A B C : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module K A] [Module K B] [Module K C]
    (d : B →ₗ[K] C) (c : A →ₗ[K] LinearMap.ker d)
    (a : L) (s : LinearMap.ker d) :
    flatTensorCocycleQuotient d c (a ⊗ₜ[K] Submodule.Quotient.mk s) =
      Submodule.Quotient.mk (LinearMap.tensorKerEquiv L L d (a ⊗ₜ[K] s)) := by
  apply (flatTensorCocycleQuotient (L := L) d c).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  unfold flatTensorCocycleQuotient
  dsimp only
  rw [LinearEquiv.symm_symm, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, AlgebraTensorModule.lTensor_tmul]
  rfl


private theorem via_tensor [Module.Flat K L]
    {A B C S Y T : Type u} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [AddCommGroup S] [AddCommGroup Y] [AddCommGroup T]
    [Module K A] [Module K B] [Module K C] [Module K S] [Module L Y] [Module L T]
    (d : B →ₗ[K] C) (c : A →ₗ[K] LinearMap.ker d)
    (e : S ≃ₗ[K] ((LinearMap.ker d) ⧸ LinearMap.range c))
    (b : ((LinearMap.ker (AlgebraTensorModule.lTensor L L d)) ⧸
        LinearMap.range (tensorCocycleCoboundary (L := L) d c)) ≃ₗ[L] Y)
    (a : Y ≃ₗ[L] T) (v : S) (s : LinearMap.ker d) (w : T)
    (hv : e v = Submodule.Quotient.mk s)
    (hw : a (b (Submodule.Quotient.mk (LinearMap.tensorKerEquiv L L d ((1 : L) ⊗ₜ[K] s)))) = w) :
    (((AlgebraTensorModule.congr (LinearEquiv.refl L L) e).trans
      ((flatTensorCocycleQuotient d c).trans b)).trans a) ((1 : L) ⊗ₜ[K] v) = w := by
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply, hv, flat_tensor_mk]
  exact hw

variable {X Y : Scheme.{u}}
variable {p : Y ⟶ Spec (CommRingCat.of L)} {q : X ⟶ Spec (CommRingCat.of K)} {g : Y ⟶ X}
variable (H : IsPullback g p q (Spec.map (CommRingCat.ofHom (algebraMap K L))))
variable {n : ℕ} (U : Fin n → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
variable [IsAffineHom (pullback.diagonal (terminal.from X))]

theorem cochain_pull_section
    (s : ∀ j k, (affineGroundStructureModuleSheaf q).obj.obj (op (U j ⊓ U k))) (j k : Fin n) :
    affinePullbackCechDegreeOne H U hU ((1 : L) ⊗ₜ[K] s) j k =
      g.app (U j ⊓ U k) (s j k) := by
  rw [affinePullbackCechDegreeOne_tmul]
  have ht := affineSectionTensorEquiv_tmul H (U j ⊓ U k) ((hU j).inf (hU k)) 1 (s j k)
  dsimp only at ht
  rw [map_one, one_mul] at ht
  exact ht

variable [Module.Flat K L]

set_option maxHeartbeats 600000 in
-- Descend from the flat tensor of the kernel through both quotient equivalences.
theorem cech_pull_section
    (s : openCoverOneCocycleSubmodule (affineGroundStructureModuleSheaf q) U) :
    ∃ t : openCoverOneCocycleSubmodule (affineGroundStructureModuleSheaf p)
        (affinePulledCover (g := g) U),
      affinePullbackLinearCechH1 H U hU ((1 : L) ⊗ₜ[K] Submodule.Quotient.mk s) =
        Submodule.Quotient.mk t ∧ ∀ i j, t.val i j = g.app (U i ⊓ U j) (s.val i j) := by
  let F := affineGroundStructureModuleSheaf q
  let G := affineGroundStructureModuleSheaf p
  let V := affinePulledCover (g := g) U
  let d := openCoverOneLinearDifferential F U
  let d' := openCoverOneLinearDifferential G V
  let x : LinearMap.ker d :=
    ⟨s.val, (openCoverOneCocycleSubmodule_eq_ker F U) ▸ s.property⟩
  let t := affinePullbackCechDegreeOne H U hU ((1 : L) ⊗ₜ[K] s.val)
  have ht : t ∈ openCoverOneCocycleSubmodule G V := by
    rw [openCoverOneCocycleSubmodule_eq_ker]
    apply LinearMap.mem_ker.mpr
    change d' t = 0
    have h := affinePullbackCech_oneDifferential H U hU ((1 : L) ⊗ₜ[K] s.val)
    have hx : d s.val = 0 := LinearMap.mem_ker.mp x.property
    rw [← h, AlgebraTensorModule.lTensor_tmul, hx, tmul_zero, map_zero]
  refine ⟨⟨t,ht⟩,?_,cochain_pull_section H U hU s.val⟩
  unfold affinePullbackLinearCechH1
  dsimp only
  refine via_tensor d _ _ _ _ _ x _ ?_ ?_ <;> rfl

theorem native_pull_section (hCover : iSup U = ⊤)
    (s : openCoverOneCocycleSubmodule (affineGroundStructureModuleSheaf q) U) :
    let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
    ∃ t : openCoverOneCocycleSubmodule (affineGroundStructureModuleSheaf p)
        (affinePulledCover (g := g) U),
      nativeStructureH1_affineFlatChange_of_finiteAffineCover H U hU hCover
        ((1 : L) ⊗ₜ[K] finiteAffineOpensCechEquivNativeH1 q U hU hCover
          (Submodule.Quotient.mk s)) =
        finiteAffineOpensCechEquivNativeH1 p (affinePulledCover (g := g) U)
          (fun j => (hU j).preimage g) (g.iSup_preimage_eq_top hCover)
          (Submodule.Quotient.mk t) ∧ ∀ i j, t.val i j = g.app (U i ⊓ U j) (s.val i j) := by
  let : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  obtain ⟨t,ht,hst⟩ := cech_pull_section H U hU s
  refine ⟨t,?_,hst⟩
  unfold nativeStructureH1_affineFlatChange_of_finiteAffineCover
  dsimp only
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, AlgebraTensorModule.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply, ht]

end WP.AlgebraicGeometry.MarkedCurves.Hodge
