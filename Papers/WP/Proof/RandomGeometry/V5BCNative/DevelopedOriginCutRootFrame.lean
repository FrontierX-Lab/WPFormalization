import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginCutPreimage
import Papers.WP.Proof.Geometry.UnipotentCentralizer

/-! The horizontal phase of these two physical cuts can be read in the
same root-anchored coordinate as the original area lift. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Set
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicCollar

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry VertexRoot OpeningHead
open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Stage1.CuspFourier WP.V5.Task2.CriticalMoving.Joint

/-- On the same strict surface, the old root-anchored contour frame
and the original labelled atlas frame differ by one original deck lift
and a single horizontal translation. -/
theorem finiteOriginUnitFrame_atlas_shift (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) :
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let A := R.cusps.atlas.scaling (R.cusps.labels i)
    let B := finiteOriginUnitFrame t R
    let Δ := R.cusps.lift.group
    ∃ (d : Δ) (τ : ℝ), ∀ z : ℍ, (B⁻¹*(d:SL(2,ℝ))*A) • z = τ +ᵥ z := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro i A B Δ
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  let w := finiteOriginPeriod t R
  let D := diagonal (Real.log w)
  have hw : 0 < w := inv_pos.mpr (div_pos (Real.sqrt_pos.mpr (by norm_num))
    (OriginLevelDictionary.actual_finiteOriginScale_positive t))
  have hNormalizedShift : D⁻¹ * unipotent w * D = unipotent 1 := by
    have hFactor : (Real.exp (Real.log w / 2))⁻¹ ^ 2 * w = 1 := by
      rw [inv_pow,pow_two,←Real.exp_add,add_halves,Real.exp_log hw,inv_mul_cancel₀ hw.ne']
    exact (diagonal_inverse_conjugate_unipotent (Real.log w) w).trans
      (congrArg unipotent hFactor)
  obtain ⟨d,hd⟩ := old_opening_origin_cusp_period_in_frame t R
  let C := B⁻¹*(d:SL(2,ℝ))*A
  have hConj : C * inFrame A (p:SL(2,ℝ)) * C⁻¹ =
      D⁻¹ * (oldOpeningOriginFrame * ((d*p*d⁻¹:Δ):SL(2,ℝ)) *
        oldOpeningOriginFrame⁻¹) * D := by
    simp only [C,B,finiteOriginUnitFrame,D,w,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hTarget : C * inFrame A (p:SL(2,ℝ)) * C⁻¹ = unipotent 1 ∨
      C * inFrame A (p:SL(2,ℝ)) * C⁻¹ = -unipotent 1 := by
    rw [hConj]
    change oldOpeningOriginFrame * ((d*p*d⁻¹:Δ):SL(2,ℝ)) *
      oldOpeningOriginFrame⁻¹ = unipotent w ∨
      oldOpeningOriginFrame * ((d*p*d⁻¹:Δ):SL(2,ℝ)) *
      oldOpeningOriginFrame⁻¹ = -unipotent w at hd
    rcases hd with h | h
    · exact .inl (by rw [h,hNormalizedShift])
    · exact .inr (by rw [h,mul_neg,neg_mul,hNormalizedShift])
  have hSource : inFrame A (p:SL(2,ℝ)) = unipotent 1 ∨
      inFrame A (p:SL(2,ℝ)) = -unipotent 1 :=
    atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  have hPossibilities : C * unipotent 1 * C⁻¹ = unipotent 1 ∨
      C * unipotent 1 * C⁻¹ = -unipotent 1 := by
    rcases hSource with h | h
    · rwa [h] at hTarget
    · rw [h,mul_neg,neg_mul] at hTarget
      rcases hTarget with hpos | hneg
      · exact .inr (neg_eq_iff_eq_neg.mp hpos)
      · exact .inl (neg_injective hneg)
  have hExact : C * unipotent 1 * C⁻¹ = unipotent 1 := by
    rcases hPossibilities with h | h
    · exact h
    · have hTrace := trace_inFrame C⁻¹ (unipotent 1)
      rw [show inFrame C⁻¹ (unipotent 1) = C * unipotent 1 * C⁻¹ by
        simp only [inFrame,inv_inv],h] at hTrace
      norm_num [unipotent,Matrix.trace,Fin.sum_univ_two] at hTrace
  have hComm : Commute (unipotent 1) C := by
    change unipotent 1 * C = C * unipotent 1
    calc
      unipotent 1 * C = (C * unipotent 1 * C⁻¹) * C :=
        congrArg (fun X => X * C) hExact.symm
      _ = C * unipotent 1 := by group
  obtain ⟨τ,hτ⟩ := signed_unipotent_of_commute 1 (by norm_num) C hComm
  exact ⟨d,τ,signed_unipotent_action C τ hτ⟩

private theorem originHeightCell_translate_frame
    (Δ : Subgroup SL(2,ℝ)) (A B : SL(2,ℝ)) (d : Δ) (τ : ℝ)
    (hShift : ∀ z : ℍ, (B⁻¹*(d:SL(2,ℝ))*A) • z = τ +ᵥ z) :
    (fun z : ℍ => (B⁻¹*(d:SL(2,ℝ))*A) • z) ⁻¹' originHeightCell Δ B =
      originHeightCell Δ A := by
  let C := B⁻¹*(d:SL(2,ℝ))*A
  have hFrame (a : Δ) :
      inFrame B (a:SL(2,ℝ)) * C =
        C * inFrame A (((d⁻¹*a*d:Δ):SL(2,ℝ))) := by
    simp only [C,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hHeight (z : ℍ) : (C • z).im = z.im := by
    rw [hShift,UpperHalfPlane.vadd_im]
  ext z
  change (C • z ∈ originHeightCell Δ B) ↔ z ∈ originHeightCell Δ A
  constructor
  · intro hz a
    let a' : Δ := d*a*d⁻¹
    have h := hz a'
    change (inFrame B (a':SL(2,ℝ)) • (C • z)).im ≤ (C • z).im at h
    rw [←mul_smul,hFrame,mul_smul,hHeight,hHeight] at h
    have ha : d⁻¹*a'*d = a := by dsimp only [a']; group
    rwa [ha] at h
  · intro hz a
    rw [←mul_smul,hFrame,mul_smul,hHeight,hHeight]
    exact hz (d⁻¹*a*d)

/-- The strict preimage of an original cubic cut consists of two vertical
lines per period in the exact old-root phase of the original physical
contour and area lift. -/
theorem actual_cubic_cut_strict_preimage_in_root_frame
    (t : StrictFiniteTree 0) (R : FiniteRealization t.val) (v w : Vertex (.inl t.val))
    (ab : ℝ × ℝ) (hV : vertexAngles (.inl t.val) v = some ab) (j k : Fin 3)
    (hCut : CutPair (.inl t.val) v j w k) :
    let Γ := actualGroup R.geometry.atlas R.geometry.holonomy
    let B := finiteOriginUnitFrame t R
    let P : PSL2 := QuotientGroup.mk B
    let Δ := R.cusps.lift.group
    ∃ x₁ x₂ : ℝ, (∀ n : ℤ, x₂ ≠ x₁+(n:ℝ)) ∧
      ∀ u : ℍ, originRedHeight Δ B u.re < u.im →
        (projection Γ (P • u) ∈
          range (fun s : ℝ => projection Γ (R.geometry.atlas.chart v • sidePoint j s)) ↔
          (∃ n : ℤ, u.re = x₁+(n:ℝ)) ∨ (∃ n : ℤ, u.re = x₂+(n:ℝ))) := by
  let := R.verticesFinite
  let := Fintype.ofFinite (Vertex (.inl t.val))
  intro Γ B P Δ
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
  let A := R.cusps.atlas.scaling (R.cusps.labels i)
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hp := atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i)
  have hForm := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  obtain ⟨q,hq,hqForm⟩ := finiteOriginUnitFrame_primitive t R
  obtain ⟨d,τ,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  let C := B⁻¹*(d:SL(2,ℝ))*A
  have hEq := originHeightCell_translate_frame Δ A B d τ hShift
  have hStrict (z : ℍ) : originRedHeight Δ B (C • z).re < (C • z).im ↔
      originRedHeight Δ A z.re < z.im := by
    have he := congrArg interior hEq
    change interior ((Homeomorph.smul C:ℍ ≃ₜ ℍ) ⁻¹' originHeightCell Δ B) =
      interior (originHeightCell Δ A) at he
    rw [←(Homeomorph.smul C).isOpenMap.preimage_interior_eq_interior_preimage
      (isometry_smul ℍ C).continuous] at he
    rw [interior_originHeightCell_eq_strict_epigraph Δ A p hp hForm,
      interior_originHeightCell_eq_strict_epigraph Δ B q hq hqForm] at he
    exact Set.ext_iff.mp he z
  have hQ (z : ℍ) :
      projection Γ (P • (C • z)) = projection Γ ((QuotientGroup.mk A:PSL2) • z) := by
    rw [show P = (QuotientGroup.mk B:PSL2) from rfl,mk_smul,mk_smul]
    change projection Γ (B • ((B⁻¹*(d:SL(2,ℝ))*A) • z)) =
      projection Γ (A • z)
    rw [mul_smul,mul_smul,smul_inv_smul,←lift_action Γ R.cusps.lift d (A • z)]
    exact projection_smul Γ (R.cusps.lift.equivalence d) (A • z)
  obtain ⟨x₁,x₂,hneq,hCutRoot⟩ := actual_cubic_cut_strict_preimage t R v w ab hV j k hCut
  refine ⟨x₁+τ,x₂+τ,fun n he => hneq n (by linarith only [he]),?_⟩
  intro u hu
  let z := C⁻¹ • u
  have hz : C • z = u := smul_inv_smul _ _
  have hx : u.re = τ + z.re := by
    rw [←hz,hShift,UpperHalfPlane.vadd_re]
  have hzu := hStrict z
  have hqz := hQ z
  rw [hz] at hzu hqz
  rw [hqz,hCutRoot z (hzu.mp hu)]
  have hCoordinate (x : ℝ) : (∃ n : ℤ, z.re = x+(n:ℝ)) ↔
      ∃ n : ℤ, u.re = x+τ+(n:ℝ) := by
    constructor <;> rintro ⟨n,hn⟩ <;> exact ⟨n,by linarith only [hn,hx]⟩
  exact or_congr (hCoordinate x₁) (hCoordinate x₂)

end WP.V5.Brownian.BC
