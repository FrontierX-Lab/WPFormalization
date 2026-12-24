import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCubicOpenEdgeSites
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

/-! The two-site locus of an open cubic red edge injects into the actual quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier

private theorem pole_frame_lower_zero_of_fix (U B : SL(2,ℝ))
    (h : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ U)
      (originKleinPole B) = originKleinPole B) : (B*U*B⁻¹) 1 0 = 0 := by
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  have hp : originKleinPole B ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm B).le
  apply (kleinAction_I_iff_lower_zero _).mp
  rw [slKleinAction_mul_closed _ _ hI,←originKleinPole_eq_actual_ideal_point,
    slKleinAction_mul_closed _ _ hp,h,originKleinPole_eq_actual_ideal_point,
    ←slKleinAction_mul_closed _ _ hI,mul_inv_cancel,map_one,kleinAction_one_closed hI]

private theorem frame_transition_lower_ne_of_poles_ne (U V : SL(2,ℝ))
    (hne : originKleinPole U ≠ originKleinPole V) : (V*U⁻¹) 1 0 ≠ 0 := by
  intro he
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_eq_norm]
  have hFix := (kleinAction_I_iff_lower_zero (V*U⁻¹)).mpr he
  have hh := congrArg (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ V⁻¹)) hFix
  rw [←slKleinAction_mul_closed _ _ hI,show V⁻¹*(V*U⁻¹) = U⁻¹ by group] at hh
  exact hne (by simpa only [originKleinPole_eq_actual_ideal_point] using hh)

private theorem unipotent_conjugate_lower (A : SL(2,ℝ)) (s : ℝ) :
    (A*unipotent s*A⁻¹) 1 0 = -s*(A 1 0)^2 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two,unipotent]
  ring

/-- The actual deck group has no nontrivial element fixing two distinct
original ideal poles. A unit cusp power fixes only its own pole. -/
theorem actual_origin_deck_fix_two_poles_eq_one (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a b d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let F := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ)))
    originKleinPole (M a) ≠ originKleinPole (M b) →
    F (originKleinPole (M a)) = originKleinPole (M a) →
    F (originKleinPole (M b)) = originKleinPole (M b) → d = 1 := by
  intro Δ i C M F hNe ha hb
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hp : p ∈ primitiveParabolics Δ := atlas_generator_primitive Δ R.cusps.atlas _
  have hForm : inFrame C p = unipotent 1 ∨ inFrame C p = -unipotent 1 :=
    atlas_generator_signed_frame Δ R.cusps.atlas _
  let e := a⁻¹*d*a
  have hMae : M a*(d:SL(2,ℝ))*(M a)⁻¹ = inFrame C (e:SL(2,ℝ)) := by
    simp only [M,e,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have ha' := pole_frame_lower_zero_of_fix (d:SL(2,ℝ)) (M a) ha
  rw [hMae] at ha'
  obtain ⟨n,hn⟩ := upper_in_frame_is_power Δ C p e hp hForm ha'
  let A := M b*(M a)⁻¹
  have hA : A 1 0 ≠ 0 := frame_transition_lower_ne_of_poles_ne (M a) (M b) hNe
  have hFrame : M b*(d:SL(2,ℝ))*(M b)⁻¹ = A*(inFrame C (e:SL(2,ℝ)))*A⁻¹ := by
    rw [←hMae]
    dsimp only [A]
    group
  have hb' := pole_frame_lower_zero_of_fix (d:SL(2,ℝ)) (M b) hb
  rw [hFrame,hn,Subgroup.coe_zpow] at hb'
  have hN := signed_inFrame_zpow_in_cusp_frame C (p:SL(2,ℝ)) 1 one_ne_zero hForm n
  simp only [mul_one] at hN
  have hz : -(n:ℝ)*(A 1 0)^2 = 0 := by
    rcases hN with hN | hN
    · rwa [hN,unipotent_conjugate_lower] at hb'
    · rw [hN,mul_neg,neg_mul] at hb'
      have he : (A*unipotent (n:ℝ)*A⁻¹) 1 0 = 0 := by simpa using hb'
      rwa [unipotent_conjugate_lower] at he
  have hn₀ : n = 0 := by
    exact_mod_cast (neg_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero _ hA)))
  have hE : e = 1 := by rw [hn,hn₀,zpow_zero]
  change a⁻¹*d*a = 1 at hE
  have he : a⁻¹*d = a⁻¹*1 := by
    simpa only [mul_assoc,mul_inv_cancel,mul_one,one_mul] using
      congrArg (fun x : Δ => x*a⁻¹) hE
  exact mul_left_cancel he

/-- A deck element mapping the exact two-site set to itself is trivial.
Torsion-freeness excludes exchanging its two ideal points. -/
theorem actual_origin_deck_preserves_two_poles_eq_one (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (a b d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let u := originKleinPole (M a)
    let v := originKleinPole (M b)
    let F := kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (d:SL(2,ℝ)))
    u ≠ v → (F u = u ∨ F u = v) → (F v = u ∨ F v = v) → d = 1 := by
  intro Δ i C M u v F hNe ha hb
  let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
  have hu : u ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm (M a)).le
  have hv : v ∈ closedBall (0:ℂ) 1 := by
    simpa only [mem_closedBall,dist_zero_right] using (originKleinPole_norm (M b)).le
  have hInj : F u ≠ F v := fun h => hNe (kleinAction_injOn_closedDisk _ hu hv h)
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hInj (ha.trans hb.symm)).elim
  · exact actual_origin_deck_fix_two_poles_eq_one t R a b d hNe ha hb
  · have hTwo (x : ℂ) (hx : x ∈ closedBall (0:ℂ) 1) :
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d^2:Δ):SL(2,ℝ))) x = F (F x) := by
      rw [Subgroup.coe_pow,pow_two,slKleinAction_mul_closed _ _ hx]
    have hU : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d^2:Δ):SL(2,ℝ))) u = u := by
      rw [hTwo u hu,ha,hb]
    have hV : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((d^2:Δ):SL(2,ℝ))) v = v := by
      rw [hTwo v hv,hb,ha]
    have hSq := actual_origin_deck_fix_two_poles_eq_one t R a b (d^2) hNe hU hV
    apply R.cusps.lift.equivalence.injective
    have hPow : (R.cusps.lift.equivalence d:Deck Γ)^2 = 1 := by rw [←map_pow,hSq,map_one]
    have hT : (R.cusps.lift.equivalence d:Deck Γ) = 1 :=
      R.geometry.holonomy.torsionFree _ 2 (by norm_num) hPow
    simpa only [map_one] using hT
  · exact (hInj (ha.trans hb.symm)).elim

/-- The open original cubic red edge injects into the same realized
quotient. An identifying deck element would preserve its exactly two
physical nearest sites and so must be the identity. -/
theorem actual_adjacent_open_cubic_edge_projection_injective (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (hN : 2 ≤ t.val.1.numLeaves)
    (v w : Vertex (.inl t.val)) (ab ef : ℝ × ℝ)
    (hV : vertexAngles (.inl t.val) v = some ab) (hW : vertexAngles (.inl t.val) w = some ef)
    (j k : Fin 3) (hSide : AdjacentSides (.inl t.val) v j w k) (d : R.cusps.lift.group) :
    let Δ := R.cusps.lift.group
    let B := (d:SL(2,ℝ))*finiteOriginKleinChart t R v
    let D := (d:SL(2,ℝ))*finiteOriginKleinChart t R w
    let p := Real.sin ab.1 / Real.sin (ab.1+ab.2)
    let q := Real.sin ef.1 / Real.sin (ef.1+ef.2)
    ∃ z y : ℍ,
      z.re = p*Real.cos ab.2 ∧ z.im = p*Real.sin ab.2 ∧
      y.re = q*Real.cos ef.2 ∧ y.im = q*Real.sin ef.2 ∧
      let U := B • z
      let V := D • y
      Set.InjOn (WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ)
        {u : ℍ | klein u ∈ segment ℝ (klein U) (klein V) ∧ u ≠ U ∧ u ≠ V} := by
  intro Δ B D p q
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let C := R.cusps.atlas.scaling (R.cusps.labels i)
  let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
  let pole (e : Δ) := originKleinPole (M e)
  obtain ⟨z,y,a,b,hzr,hzi,hyr,hyi,hA,hB,hNe,hEdge⟩ :=
    actual_adjacent_open_cubic_edge_exactly_two_sites t R hN v w ab ef hV hW j k hSide d
  refine ⟨z,y,hzr,hzi,hyr,hyi,?_⟩
  intro U V x hx u hu he
  obtain ⟨γ,hγ⟩ := (WP.Geometry.HyperbolicModel.OrbitSurface.projection_eq_iff Δ x u).mp he
  have hAct : (γ:SL(2,ℝ)) • x = u := hγ
  have hM (e : Δ) : M (γ*e) = M e*(γ:SL(2,ℝ))⁻¹ := by
    simp only [M,Subgroup.coe_inv,Subgroup.coe_mul,mul_inv_rev,mul_assoc]
  have hHeight (e : Δ) : (M (γ*e) • u).im = (M e • x).im := by
    rw [←hAct,hM,mul_smul,inv_smul_smul]
  have hPole (e : Δ) : pole (γ*e) =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (γ:SL(2,ℝ))) (pole e) := by
    change originKleinPole (M (γ*e)) = _
    rw [hM,originKleinPole_precompose]
  obtain ⟨hxMax,hxEq⟩ := hEdge x hx.1 hx.2.1 hx.2.2
  obtain ⟨huMax,huEq⟩ := hEdge u hu.1 hu.2.1 hu.2.2
  have hMapped (e : Δ) (hEq : (M e • x).im = (M a • x).im) :
      pole (γ*e) = pole a ∨ pole (γ*e) = pole b := by
    apply (huEq (γ*e)).mp
    apply le_antisymm (huMax (γ*e))
    have hOne := hHeight (γ⁻¹*a)
    rw [show γ*(γ⁻¹*a) = a by group] at hOne
    rw [hOne,hHeight,hEq]
    exact hxMax (γ⁻¹*a)
  have ha := hMapped a rfl
  have hb := hMapped b ((hxEq b).mpr (.inr rfl))
  rw [hPole] at ha hb
  have hγ₀ : γ = 1 := actual_origin_deck_preserves_two_poles_eq_one t R a b γ hNe ha hb
  simpa only [hγ₀,Subgroup.coe_one,one_smul] using hAct


end WP.V5.Brownian.BC
