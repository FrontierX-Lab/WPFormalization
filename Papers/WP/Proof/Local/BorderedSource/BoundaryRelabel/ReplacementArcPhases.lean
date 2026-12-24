import Papers.WP.Proof.Local.ConformalWitness.RootedGeodesics.PrimitiveParameters
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcDeckReadout
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ReplacementArcNoncyclic

/-! Two points of the original projected geodesic traces choose genuine
aligned lift phases in full primitive periods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open Set Function
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops Axial.PrimitiveRoots
open WP.V5.Local.ConformalWitness.RootedGeodesics (primitive_axis_periodic primitive_axis_translate)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "π" => OrbitSurface.projection Γ

private theorem primitive_period_between_points (u : PrimitiveAxis (DeckGroup Γ) univ)
    (p q : OrbitSurface Γ) (hp : p ∈ (primitiveLoop Γ u).trace)
    (hq : q ∈ (primitiveLoop Γ u).trace) (hNe : p ≠ q) :
    ∃ s t : ℝ, s < t ∧ t < s+u.period ∧ π (u.axis s) = p ∧ π (u.axis t) = q := by
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hq
  let s := (i : ℝ) * u.period
  let r := (j : ℝ) * u.period
  let t := toIcoMod u.period_pos s r
  have hS : π (u.axis s) = p := hi
  have hR : π (u.axis r) = q := hj
  have ht := toIcoMod_mem_Ico u.period_pos s r
  obtain ⟨_,m,hm⟩ := (toIcoMod_eq_iff u.period_pos).mp
    (show t = toIcoMod u.period_pos s r from rfl)
  have hT : π (u.axis t) = q := calc
    π (u.axis t) = π (u.axis (t+m • u.period)) :=
      ((primitive_axis_periodic Γ u).zsmul m t).symm
    _ = π (u.axis r) := congrArg (π ∘ u.axis) hm.symm
    _ = q := hR
  refine ⟨s,t,lt_of_le_of_ne ht.1 ?_,ht.2,hS,hT⟩
  intro he
  exact hNe (hS.symm.trans ((congrArg (π ∘ u.axis) he).trans hT))

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private def parameterArc (a : ℝ → ℍ) (ha : Continuous a) (s t : ℝ) :
    Path (a s) (a t) where
  toFun := fun x => a (s + (x : ℝ)*(t-s))
  continuous_toFun := ha.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))
  source' := by simp
  target' := by simp

/-- The two crossing points admit four genuine oriented lifted arcs with a
common initial lift and actual terminal deck transformations. The old/new
based period words are exactly the two shared-factor products. -/
theorem primitive_arc_quartet_original_deck_words (old new : PrimitiveAxis (DeckGroup Γ) univ)
    (hDistinct : Classes.classOf Γ old ≠ Classes.classOf Γ new)
    (p q : OrbitSurface Γ) (hNe : p ≠ q)
    (hp : p ∈ (primitiveLoop Γ old).trace ∩ (primitiveLoop Γ new).trace)
    (hq : q ∈ (primitiveLoop Γ old).trace ∩ (primitiveLoop Γ new).trace) :
    ∃ (s₀ s₁ t₀ t₁ : ℝ) (b d : Γ),
      let x := old.axis s₀
      let y := old.axis s₁
      let go := (deckEquiv Γ).symm old.deck
      let gn := b * (deckEquiv Γ).symm new.deck * b⁻¹
      s₀ < s₁ ∧ s₁ < s₀+old.period ∧ t₀ < t₁ ∧ t₁ < t₀+new.period ∧
      π x = p ∧ π y = q ∧ (b : SL(2, ℝ)) • new.axis t₀ = x ∧
      (b : SL(2, ℝ)) • new.axis t₁ = (d : SL(2, ℝ)) • y ∧
      ∃ (A : Path x ((1 : Γ) • y)) (B : Path x (d • y))
        (C : Path x (go⁻¹ • y)) (D : Path x ((gn⁻¹*d) • y)),
        (∀ u : I, A u = old.axis (s₀+(u : ℝ)*(s₁-s₀))) ∧
        (∀ u : I, B u = (b : SL(2, ℝ)) • new.axis (t₀+(u : ℝ)*(t₁-t₀))) ∧
        (∀ u : I, C u = old.axis (s₀+(u : ℝ)*(s₁-old.period-s₀))) ∧
        (∀ u : I, D u = (b : SL(2, ℝ)) • new.axis (t₀+(u : ℝ)*(t₁-new.period-t₀))) ∧
        let a := projectReplacementArc Γ 1 A
        let b₀ := projectReplacementArc Γ d B
        let c := projectReplacementArc Γ go⁻¹ C
        let d₀ := projectReplacementArc Γ (gn⁻¹*d) D
        let E := replacementDeckReadout Γ y
        E (replacementArcClass a b₀) * E (replacementArcClass b₀ c) = go⁻¹ ∧
        E (replacementArcClass b₀ c) * E (replacementArcClass c d₀) = d⁻¹ * gn⁻¹ * d ∧
        E (replacementArcClass b₀ c) ∉ Subgroup.zpowers go ∧
        E (replacementArcClass c d₀) ∉ Subgroup.zpowers go := by
  obtain ⟨s₀,s₁,hs,hsP,hsp,hsq⟩ := primitive_period_between_points Γ old p q hp.1 hq.1 hNe
  obtain ⟨t₀,t₁,ht,htP,htp,htq⟩ := primitive_period_between_points Γ new p q hp.2 hq.2 hNe
  obtain ⟨b,hb⟩ := (OrbitSurface.projection_eq_iff Γ (new.axis t₀) (old.axis s₀)).mp (htp.trans hsp.symm)
  let N (t : ℝ) := (b : SL(2, ℝ)) • new.axis t
  have hN : Continuous N := (continuous_const_smul (b : SL(2, ℝ))).comp new.isometry.continuous
  have hdP : π (old.axis s₁) = π (N t₁) := by
    change π (old.axis s₁) = π (b • new.axis t₁)
    rw [OrbitSurface.projection_smul,hsq,htq]
  obtain ⟨d,hd⟩ := (OrbitSurface.projection_eq_iff Γ (old.axis s₁) (N t₁)).mp hdP
  refine ⟨s₀,s₁,t₀,t₁,b,d,hs,hsP,ht,htP,hsp,hsq,hb,hd.symm,?_⟩
  let x := old.axis s₀
  let y := old.axis s₁
  let go := (deckEquiv Γ).symm old.deck
  let gn := b * (deckEquiv Γ).symm new.deck * b⁻¹
  have hOldShift : old.axis (s₁-old.period) = go⁻¹ • y := by
    have h := zpow_smul_axis (go : SL(2, ℝ)) old.axis old.period
      (primitive_axis_translate Γ old) (-1 : ℤ) s₁
    simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg,Subgroup.smul_def,
      Subgroup.coe_inv] using h.symm
  have hNewShift : N (t₁-new.period) = (gn⁻¹*d) • y := by
    let g := (deckEquiv Γ).symm new.deck
    have hShift : new.axis (t₁-new.period) = g⁻¹ • new.axis t₁ := by
      have h := zpow_smul_axis (g : SL(2, ℝ)) new.axis new.period
        (primitive_axis_translate Γ new) (-1 : ℤ) t₁
      simpa only [zpow_neg_one,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg,Subgroup.smul_def,
        Subgroup.coe_inv] using h.symm
    calc
      N (t₁-new.period) = (b * g⁻¹) • new.axis t₁ := by
        change b • new.axis (t₁-new.period) = _
        rw [hShift,mul_smul]
      _ = gn⁻¹ • N t₁ := by
        have he : b * g⁻¹ = gn⁻¹ * b := by dsimp [gn,g]; group
        rw [he,mul_smul]
        rfl
      _ = (gn⁻¹*d) • y := by
        rw [←hd,mul_smul]
  let A : Path x ((1 : Γ) • y) :=
    (parameterArc old.axis old.isometry.continuous s₀ s₁).cast rfl (one_smul Γ y)
  let B : Path x (d • y) := (parameterArc N hN t₀ t₁).cast hb.symm hd
  let C : Path x (go⁻¹ • y) :=
    (parameterArc old.axis old.isometry.continuous s₀ (s₁-old.period)).cast rfl hOldShift.symm
  let D : Path x ((gn⁻¹*d) • y) :=
    (parameterArc N hN t₀ (t₁-new.period)).cast hb.symm hNewShift.symm
  refine ⟨A,B,C,D,fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl,?_⟩
  dsimp only
  rw [replacement_arc_deck_readout,replacement_arc_deck_readout,replacement_arc_deck_readout]
  refine ⟨by group,by group,?_,?_⟩
  · have hBnc : d ∉ Subgroup.zpowers go :=
      replacement_arc_factor_not_cuff_power Γ old new hDistinct b d ht.ne hb hd.symm
    intro h
    have hd' := (Subgroup.zpowers go).mul_mem h (Subgroup.mem_zpowers go)
    rw [show d⁻¹ * go⁻¹ * go = d⁻¹ by group] at hd'
    exact hBnc (by simpa only [inv_inv] using (Subgroup.zpowers go).inv_mem hd')
  · have ht' : t₀ ≠ t₁-new.period := by
      intro he
      linarith
    have hDnc : gn⁻¹*d ∉ Subgroup.zpowers go :=
      replacement_arc_factor_not_cuff_power Γ old new hDistinct b (gn⁻¹*d) ht' hb hNewShift
    intro h
    have hd' := (Subgroup.zpowers go).mul_mem
      ((Subgroup.zpowers go).inv_mem (Subgroup.mem_zpowers go)) h
    have hEq : go⁻¹ * ((go⁻¹)⁻¹ * (gn⁻¹*d)) = gn⁻¹*d := by group
    change go⁻¹ * ((go⁻¹)⁻¹ * (gn⁻¹*d)) ∈ Subgroup.zpowers go at hd'
    exact hDnc (hEq ▸ hd')

#print axioms primitive_arc_quartet_original_deck_words

end WP.V5.BoundaryRelabelProposal
