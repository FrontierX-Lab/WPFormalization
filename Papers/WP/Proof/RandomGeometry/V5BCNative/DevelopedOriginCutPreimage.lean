import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCutMidpoint
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedPeriod

/-! The two vertical cuts in the actual developed origin cell are exactly
the strict lifts of the original cut geodesic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps

namespace WP.V5.Brownian.BC

private theorem cusp_period_action (Δ : Subgroup SL(2,ℝ)) (A : SL(2,ℝ)) (p : Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1)
    (n : ℤ) (z : ℍ) : inFrame A ((p^n : Δ) : SL(2,ℝ)) • z = (n:ℝ) +ᵥ z := by
  have h := framed_parabolic_zpow A p 1 hForm n z
  rw [mul_one] at h
  change (A⁻¹*((p^n:Δ):SL(2,ℝ))*A) • z = _
  rw [mul_smul,mul_smul,Subgroup.coe_zpow,h,inv_smul_smul]

/-- A strict point in the original height cell has only the horizontal
period copies among its other maximal lifts. -/
theorem originHeightCell_lift_eq_period_shift
    (Δ : Subgroup SL(2,ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (A : SL(2,ℝ)) (p : Δ) (hp : p ∈ primitiveParabolics Δ)
    (hForm : inFrame A p = unipotent 1 ∨ inFrame A p = -unipotent 1) {u v : ℍ}
    (hU : originRedHeight Δ A u.re < u.im) (hV : v ∈ originHeightCell Δ A)
    (hQ : OrbitSurface.projection Δ (A • u) = OrbitSurface.projection Δ (A • v)) :
    ∃ n : ℤ, v = (n:ℝ) +ᵥ u := by
  have hu := (originHeightCell_mem_iff_redHeight Δ A p hp hForm u).mpr hU.le
  obtain ⟨a,hA⟩ := (OrbitSurface.projection_eq_iff Δ _ _).mp hQ
  have ha : inFrame A (a:SL(2,ℝ)) • u = v := by
    apply MulAction.injective A
    change A • ((A⁻¹*(a:SL(2,ℝ))*A) • u) = A • v
    rw [mul_smul,mul_smul,smul_inv_smul]
    exact hA
  have hInv : inFrame A ((a⁻¹:Δ):SL(2,ℝ)) = (inFrame A (a:SL(2,ℝ)))⁻¹ := by
    simp only [inFrame,Subgroup.coe_inv,mul_inv_rev,inv_inv]
    group
  have hEq : v.im = u.im := by
    apply le_antisymm
    · rw [←ha]
      exact hu a
    · have hv := hV a⁻¹
      rw [hInv,←ha,inv_smul_smul] at hv
      exact hv.trans_eq (congrArg UpperHalfPlane.im ha)
  have hc : inFrame A (a:SL(2,ℝ)) 1 0 = 0 := by
    by_contra h
    have hTie :=
      (originRedHeight_eq_height_iff_nonstabilizing_tie Δ A p hp hForm hu).mpr
        ⟨a,h,ha ▸ hEq⟩
    exact hU.ne hTie.symm
  obtain ⟨n,rfl⟩ := upper_in_frame_is_power Δ A p a hp hForm hc
  exact ⟨n,ha.symm.trans (cusp_period_action Δ A p hForm n u)⟩

open Common WP.V5.Brownian.BC.Geometry VertexRoot
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving.Joint

/-- In the strict development of the same original origin cusp, the
projection lies on an actual cut precisely on either of its two
vertical lines modulo the period. -/
theorem actual_cubic_cut_strict_preimage
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (j k : Fin 3)
    (hCut : CutPair (.inl t.val) v j w k) :
    letI := R.verticesFinite
    letI := Fintype.ofFinite (Vertex (.inl t.val))
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let P : PSL2 := QuotientGroup.mk A
    let Δ := R.cusps.lift.group
    ∃ x₁ x₂ : ℝ, (∀ n : ℤ, x₂ ≠ x₁+(n:ℝ)) ∧
      ∀ u : ℍ, originRedHeight Δ A u.re < u.im →
        (projection Γ (P • u) ∈
          range (fun s : ℝ => projection Γ (R.geometry.atlas.chart v • sidePoint j s)) ↔
          (∃ n : ℤ, u.re = x₁+(n:ℝ)) ∨ (∃ n : ℤ, u.re = x₂+(n:ℝ))) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ i A P Δ
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hp := atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i)
  have hForm := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  let s₀ := vertexCentre (.inl t.val) v j
  let Q (s : ℝ) := R.geometry.atlas.chart v • sidePoint j s
  obtain ⟨a,b,_,haRed,hbRed,_,_,_,_,_,hDistinct,ha,hb⟩ :=
    actual_cubic_cut_midpoint_on_red_circle t R v w ab hV j k hCut
  let sideLift (a : Deck Γ) (s : ℝ) := (P⁻¹*(a:PSL2)⁻¹) • Q s
  let z := sideLift a s₀
  let z' := sideLift b s₀
  have hProj (a : Deck Γ) (s : ℝ) :
      projection Γ (P • sideLift a s) = projection Γ (Q s) := by
    dsimp only [sideLift]
    rw [mul_smul,smul_inv_smul]
    exact projection_smul Γ a⁻¹ (Q s)
  have hShift (u : ℍ) (n : ℤ) :
      projection Γ (P • ((n:ℝ) +ᵥ u)) = projection Γ (P • u) := by
    rw [←cusp_period_action Δ A p hForm n u,show P = (QuotientGroup.mk A:PSL2) from rfl,mk_smul]
    change projection Γ (A • ((A⁻¹*((p^n:Δ):SL(2,ℝ))*A) • u)) = projection Γ (A • u)
    rw [mul_smul,mul_smul,smul_inv_smul]
    rw [←lift_action Γ R.cusps.lift (p^n) (A • u)]
    exact projection_smul Γ (R.cusps.lift.equivalence (p^n)) (A • u)
  have hQuotient (u : ℍ) (hu : originRedHeight Δ A u.re < u.im)
      (d : Deck Γ) (s : ℝ) (hs : sideLift d s ∈ originHeightCell Δ A)
      (hq : projection Γ (Q s) = projection Γ (P • u)) :
      ∃ n : ℤ, u.re = (sideLift d s).re+(n:ℝ) := by
    have hEq : OrbitSurface.projection Δ (A • u) =
        OrbitSurface.projection Δ (A • sideLift d s) := by
      apply (liftForward_bijective Γ R.cusps.lift).injective
      change projection Γ (A • u) = projection Γ (A • sideLift d s)
      simpa only [show P = (QuotientGroup.mk A:PSL2) from rfl,mk_smul] using
        hq.symm.trans (hProj d s).symm
    obtain ⟨n,hn⟩ := originHeightCell_lift_eq_period_shift Δ A p hp hForm hu hs hEq
    refine ⟨-n,?_⟩
    have he := congrArg UpperHalfPlane.re hn
    rw [UpperHalfPlane.vadd_re] at he
    push_cast
    linarith only [he]
  have hRed (u : ℍ) (hu : u ∈ frontier (originHeightCell Δ A)) :
      u.im = originRedHeight Δ A u.re := by
    rwa [frontier_originHeightCell_eq_red_graph Δ A p hp hForm] at hu
  have hVert (u m : ℍ) (n : ℤ) (hn : u.re = m.re+(n:ℝ)) (hy : u.im = m.im) :
      u = (n:ℝ) +ᵥ m := by
    apply UpperHalfPlane.ext
    apply Complex.ext
    · change u.re = ((n:ℝ) +ᵥ m).re
      rw [UpperHalfPlane.vadd_re,add_comm]
      exact hn
    · change u.im = ((n:ℝ) +ᵥ m).im
      rw [UpperHalfPlane.vadd_im]
      exact hy
  refine ⟨z.re,z'.re,hDistinct,fun u hu => ⟨?_,?_⟩⟩
  · rintro ⟨s,hs⟩
    rcases le_total s s₀ with hs₀|hs₀
    · have h := ha s hs₀
      change (sideLift a s).re = z.re ∧
        (sideLift a s).im = z.im * Real.exp (s₀-s) ∧
        sideLift a s ∈ originHeightCell Δ A at h
      exact Or.inl (by simpa only [h.1] using hQuotient u hu a s h.2.2 hs)
    · have h := hb s hs₀
      change (sideLift b s).re = z'.re ∧
        (sideLift b s).im = z'.im * Real.exp (s-s₀) ∧
        sideLift b s ∈ originHeightCell Δ A at h
      exact Or.inr (by simpa only [h.1] using hQuotient u hu b s h.2.2 hs)
  · have hRatio (z₀ : ℍ) (hz₀ : z₀ ∈ frontier (originHeightCell Δ A))
        (n : ℤ) (hn : u.re = z₀.re+(n:ℝ)) : 1 < u.im / z₀.im := by
      rw [hn,originRedHeight_int_periodic Δ A p hp hForm,←hRed z₀ hz₀] at hu
      exact (lt_div_iff₀ z₀.im_pos).mpr (by simpa only [one_mul] using hu)
    rintro (⟨n,hn⟩|⟨n,hn⟩)
    · have hPosRatio := hRatio z haRed n hn
      let l := Real.log (u.im/z.im)
      let s := s₀-l
      have hs : s ≤ s₀ := sub_le_self _ (Real.log_pos hPosRatio).le
      have h := ha s hs
      change (sideLift a s).re = z.re ∧
        (sideLift a s).im = z.im * Real.exp (s₀-s) ∧
        sideLift a s ∈ originHeightCell Δ A at h
      have hY : (sideLift a s).im = u.im := by
        rw [h.2.1,show s₀-s=l by dsimp only [s]; ring,
          Real.exp_log (zero_lt_one.trans hPosRatio)]
        field_simp [z.im_pos.ne']
      have hU := hVert u (sideLift a s) n (by rwa [h.1]) hY.symm
      exact ⟨s,(hProj a s).symm.trans (by rw [hU,hShift])⟩
    · have hPosRatio := hRatio z' hbRed n hn
      let l := Real.log (u.im/z'.im)
      let s := s₀+l
      have hs : s₀ ≤ s := le_add_of_nonneg_right (Real.log_pos hPosRatio).le
      have h := hb s hs
      change (sideLift b s).re = z'.re ∧
        (sideLift b s).im = z'.im * Real.exp (s-s₀) ∧
        sideLift b s ∈ originHeightCell Δ A at h
      have hY : (sideLift b s).im = u.im := by
        rw [h.2.1,show s-s₀=l by dsimp only [s]; ring,
          Real.exp_log (zero_lt_one.trans hPosRatio)]
        field_simp [z'.im_pos.ne']
      have hU := hVert u (sideLift b s) n (by rwa [h.1]) hY.symm
      exact ⟨s,(hProj b s).symm.trans (by rw [hU,hShift])⟩

end WP.V5.Brownian.BC
