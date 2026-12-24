import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteOriginPrimitive
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafFoldMatrices
import Papers.WP.Proof.Local.CoreSL.AxisToPSL

/-! The two original child-fold generators multiply to a primitive
hyperbolic deck transformation of the actual finite realization. -/

noncomputable section
set_option autoImplicit false

open Set
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common OpeningHead WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreSL WP.V5.Stage1.CoherentLift
open WP.V5.Local.BorderedWP.TraceCoordinates (sl_mk_eq_sign)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge Axial

local notation "q" => (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)) : SL(2, ℝ) →* PSL2)

private theorem finiteFoldWord_leaf {t : FiniteTree} (D : DevelopingRealization (.inl t))
    (v : OpeningFoldIndex t) :
    finiteOriginFoldWords D (FreeGroup.of v) = actualFiniteLeafDeck D.atlas D.holonomy v := by
  apply Subtype.ext
  rw [finiteOriginFoldWords_coe,openingFoldHom,FreeGroup.lift_apply_of,openingFoldGenerator_zero]
  rfl

/-- The exponent of a single original leaf fold certifies that a product
of two distinct positive leaf folds is primitive in the original deck group. -/
theorem actual_finite_leaf_pair_primitive {t : FiniteTree} (D : DevelopingRealization (.inl t))
    (v w : OpeningFoldIndex t) (hvw : v ≠ w) :
    IsPrimitiveDeck (actualGroup D.atlas D.holonomy)
      (actualFiniteLeafDeck D.atlas D.holonomy v * actualFiniteLeafDeck D.atlas D.holonomy w) := by
  classical
  let E := finiteOriginFoldWords D
  let χ : FreeGroup (OpeningFoldIndex t) →* Multiplicative ℤ :=
    FreeGroup.lift (fun u => Multiplicative.ofAdd (if u = v then 1 else 0))
  apply origin_factor_primitive D _
    (χ.comp E.symm.toMonoidHom)
  rw [←finiteFoldWord_leaf D v,←finiteFoldWord_leaf D w,←map_mul]
  change Multiplicative.toAdd (χ (E.symm (E (FreeGroup.of v * FreeGroup.of w)))) = 1
  rw [MulEquiv.symm_apply_apply,map_mul,toAdd_mul]
  simp [χ,hvw.symm]

/-- The two literal child folds have an original hyperbolic axis whose
period is their physical minimum displacement. -/
theorem exists_actual_bc_two_leaf_primitive_axis (p : ℝ × ℝ)
    (hp : p ∈ actualBCTwoLeafOpenCell)
    (D : DevelopingRealization (.inl (actualBCTwoLeafTree p))) :
    let t := actualBCTwoLeafTree p
    let vL : OpeningFoldIndex t := ⟨addressVertex (.inl t) [false] (by rfl),by rfl⟩
    let vR : OpeningFoldIndex t := ⟨addressVertex (.inl t) [true] (by rfl),by rfl⟩
    let g := actualFiniteLeafDeck D.atlas D.holonomy vL *
      actualFiniteLeafDeck D.atlas D.holonomy vR
    let Γ := actualGroup D.atlas D.holonomy
    ∃ a : PSLAxis Γ, a.deck = g ∧ a.period = physicalLength (g : PSL2) := by
  intro t vL vR g Γ
  let v := addressVertex (.inl t) [] (by rfl)
  let x := vertexLambdas (.inl t) v 1
  let y := vertexLambdas (.inl t) v 2
  have hv : vL ≠ vR := by
    intro h
    have hAddress := congrArg (fun z : OpeningFoldIndex t => z.val.val) h
    change (some [false] : Option (List Bool)) = some [true] at hAddress
    simp at hAddress
  have hPrim : IsPrimitiveDeck Γ g := actual_finite_leaf_pair_primitive D vL vR hv
  obtain ⟨A,hA,hTr⟩ := actual_bc_two_leaf_child_pair_trace p hp D.atlas
  change Matrix.trace A.val = 2 - (x+y+1)^2/(x*y) at hTr
  obtain ⟨_,h₁,h₂⟩ := actual_bc_two_leaf_root_lambda p
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos hp.1 hp.2.1) hp.2.2
  have hx : 0 < x := by
    change 0 < vertexLambdas (.inl t) v 1
    rw [h₁]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 (by linarith [hp.2.1,hp.2.2])) hS
  have hy : 0 < y := by
    change 0 < vertexLambdas (.inl t) v 2
    rw [h₂]
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp.2.1 (by linarith [hp.1,hp.2.2])) hS
  have h4 : 4 < (x+y+1)^2/(x*y) := by
    apply (lt_div_iff₀ (mul_pos hx hy)).mpr
    nlinarith only [sq_nonneg (x-y),hx,hy]
  have hAbs : 2 < |Matrix.trace A.val| := by
    rw [hTr,abs_of_neg (by linarith)]
    linarith
  obtain ⟨P,hP⟩ := QuotientGroup.mk_surjective (D.atlas.chart v)
  change q P = D.atlas.chart v at hP
  let l := finiteAtlasLift D.atlas D.holonomy
  let _ : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let d : l.group := l.equivalence.symm g
  have hd : l.equivalence d = g := l.equivalence.apply_symm_apply g
  have hg : q (P * A * P⁻¹) = (g : PSL2) := by
    change q A = (D.atlas.chart v)⁻¹ * (g : PSL2) * D.atlas.chart v at hA
    rw [map_mul,map_mul,map_inv,hP,hA]
    group
  have hSL : (QuotientGroup.mk d.val : PSL2) = QuotientGroup.mk (P * A * P⁻¹) := by
    rw [l.projects,hd]
    exact hg.symm
  have hHyp : 2 < |Matrix.trace d.val.val| := by
    rcases sl_mk_eq_sign _ _ hSL with h | h
    · rwa [h,trace_conjugate]
    · rw [h]
      change 2 < |Matrix.trace (-(P * A * P⁻¹).val)|
      rwa [Matrix.trace_neg,abs_neg,trace_conjugate]
  have hPowers (b : l.group) (n : ℕ) (hn : 2 ≤ n) : b^n ≠ d := by
    intro he
    apply hPrim.2 (l.equivalence b) n hn
    simpa only [map_pow,hd] using congrArg l.equivalence he
  let a := axisToPSL Γ l (primitiveAxis l.group d hHyp hPowers)
  refine ⟨a,?_,?_⟩
  · change l.equivalence ((deckEquiv l.group).symm (deckEquiv l.group d)) = _
    rwa [MulEquiv.symm_apply_apply]
  · change translationLength d.val = physicalLength (g : PSL2)
    have he : (QuotientGroup.mk d.val : PSL2) = (g : PSL2) := by rw [l.projects,hd]
    change physicalLength (QuotientGroup.mk d.val : PSL2) = _
    rw [he]

end WP.V5.Brownian.BC.FiniteForestGeometry
