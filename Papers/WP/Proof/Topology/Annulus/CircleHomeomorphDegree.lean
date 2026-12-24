import Papers.WP.Proof.Topology.Annulus.CirclePrimitive
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

/-! A homeomorphism of the actual additive circle has real covering
displacement exactly one of the two primitive generators. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set
open scoped unitInterval

namespace WP.Topology.SimpleLoopPrimitive

open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel.FreeLoops (eq_or_inv_of_primitive_zpow)

private theorem mapped_standard_loop_primitive (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    IsPrimitiveClass (mapLoop ⟨h,h.continuous⟩ standardAddLoop) := by
  let g := mapLoop (⟨h,h.continuous⟩ : C(UnitAddCircle,UnitAddCircle)) standardAddLoop
  let f : C(UnitAddCircle,UnitAddCircle) := ⟨h.symm,h.symm.continuous⟩
  have hEq : mapLoop f g = standardAddLoop := by
    apply mapLoop_eq_of_pointwise
    intro t
    exact h.symm_apply_apply (standardAddLoop.map t)
  exact primitive_of_map f g (hEq.symm ▸ standardAddLoop_primitive)

/-- The real lift of one actual circle traversal under any homeomorphism
ends exactly one unit to the right or to the left of its starting point. -/
theorem circle_homeomorph_real_lift_degree (h : UnitAddCircle ≃ₜ UnitAddCircle) :
    ∃ u : C(unitInterval,ℝ), (∀ t : unitInterval, (u t : UnitAddCircle) = h ((t:ℝ) : UnitAddCircle)) ∧
      (u 1 = u 0 + 1 ∨ u 1 = u 0 - 1) := by
  let g := mapLoop (⟨h,h.continuous⟩ : C(UnitAddCircle,UnitAddCircle)) standardAddLoop
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective (g.map 0)
  have hr' : g.map 0 = (r : UnitAddCircle) := hr.symm
  obtain ⟨u,hU,_⟩ := unitCover.isCoveringMap.exists_path_lifts g.map r hr'
  have hu (t : unitInterval) : (u t : UnitAddCircle) = g.map t := congrFun hU t
  have hEnds : (u 1 : UnitAddCircle) = (u 0 : UnitAddCircle) :=
    (hu 1).trans (g.closed.symm.trans (hu 0).symm)
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp (by
    rw [AddCircle.coe_sub,hEnds,sub_self] : ((u 1-u 0 : ℝ) : UnitAddCircle) = 0)
  have hReal : u 1-u 0 = (n:ℝ) := by simpa only [zsmul_eq_mul,mul_one] using hn.symm
  let E₀ : ((↑) : ℝ → UnitAddCircle) ⁻¹' {g.map 0} := ⟨u 0,hu 0⟩
  let E₁ : ((↑) : ℝ → UnitAddCircle) ⁻¹' {g.map 0} := ⟨u 1,(hu 1).trans g.closed.symm⟩
  let path : Path (u 0) (u 1) := ⟨u,rfl,rfl⟩
  let M := unitCover.fundamentalGroupEquiv E₀
  let G : (Multiplicative IntegerDeck)ᵐᵒᵖ := MulOpposite.op (Multiplicative.ofAdd unitDeck)
  have hValue (m : ℤ) : (G^m).unop.toAdd.val = (m:ℝ) := by
    change ((m • unitDeck : IntegerDeck).val) = (m:ℝ)
    simp only [AddSubgroup.coe_zsmul,unitDeck,zsmul_eq_mul,mul_one]
  have hMono : M (basedClass g) = G^n := by
    change unitCover.fundamentalGroupToMulOpposite E₀ (basedClass g) = G^n
    apply unitCover.fundamentalGroupToMulOpposite_apply_eq_Iff.mpr
    have hv := unitCover.isCoveringMap.monodromy_eq_of_map_eq
      (γ := (basedClass g).toPath) (ex := E₀) (ey := E₁)
      (.mk path) (by
        rw [← Path.Homotopic.Quotient.mk_map]
        change Path.Homotopic.Quotient.mk (path.map _) =
          (Path.Homotopic.Quotient.mk (basedPath g)).cast _ _
        rw [←Path.Homotopic.Quotient.mk_cast]
        apply congrArg Path.Homotopic.Quotient.mk
        apply Path.ext
        funext t
        exact hu t)
    have hv' : unitCover.isCoveringMap.monodromy (basedClass g) E₀ = E₁ := hv
    rw [hv']
    change (G^n).unop.toAdd.val + u 0 = u 1
    rw [hValue]
    linarith only [hReal]
  have hPrim := mapped_standard_loop_primitive h
  have hClass : basedClass g = (M.symm G)^n := by
    apply M.injective
    rwa [map_zpow,M.apply_symm_apply]
  have hd := eq_or_inv_of_primitive_zpow (M.symm G) (basedClass g) hPrim n hClass
  refine ⟨u,hu,?_⟩
  rcases hd with he | he
  · have hG : G^n = G := hMono.symm.trans ((congrArg M he).trans (M.apply_symm_apply G))
    have hVal := congrArg (fun c : (Multiplicative IntegerDeck)ᵐᵒᵖ => c.unop.toAdd.val) hG
    have hOne : G.unop.toAdd.val = (1:ℝ) := rfl
    change (G^n).unop.toAdd.val = G.unop.toAdd.val at hVal
    rw [hValue,hOne] at hVal
    exact Or.inl (by linarith only [hReal,hVal])
  · have hG : G^n = G⁻¹ := hMono.symm.trans ((congrArg M he).trans (by rw [map_inv,M.apply_symm_apply]))
    have hVal := congrArg (fun c : (Multiplicative IntegerDeck)ᵐᵒᵖ => c.unop.toAdd.val) hG
    have hNeg : (G⁻¹).unop.toAdd.val = (-1:ℝ) := rfl
    change (G^n).unop.toAdd.val = (G⁻¹).unop.toAdd.val at hVal
    rw [hValue,hNeg] at hVal
    exact Or.inr (by linarith only [hReal,hVal])

end WP.Topology.SimpleLoopPrimitive
