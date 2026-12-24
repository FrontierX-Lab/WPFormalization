import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootRedCubicEdge
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginKleinContactClassification
import Papers.WP.Proof.Geometry.ParabolicPowerFrame

/-! Every finite point of the actual root graph has two distinct nearest
original origin poles in the original realized atlas frame. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicMargulis WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry OpeningHead
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CuspFourier

/-- A point of the exact original root red graph gives two distinct
physical origin poles with their same maximal original height.
The maximality uses the whole same realized deck orbit. -/
theorem actual_root_red_point_has_distinct_maximal_sites (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℍ) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let Z := P • q
    q ∈ frontier (originHeightCell Δ P) →
    ∃ a b : Δ, originKleinPole (M a) ≠ originKleinPole (M b) ∧
      (M a • Z).im = q.im ∧ (M b • Z).im = q.im ∧
      ∀ e : Δ, (M e • Z).im ≤ q.im := by
  intro Δ P i C M Z hRed
  let : DiscreteTopology Δ := R.cusps.discrete
  let : IsCancelSMul Δ ℍ := R.cusps.free
  obtain ⟨hCell,σ,hσ,hTie⟩ := (finiteOrigin_actual_red_frontier_iff_deck_tie t R q).mp hRed
  obtain ⟨d,τ,hShift⟩ := finiteOriginUnitFrame_atlas_shift t R
  change ∀ z : ℍ, (P⁻¹*(d:SL(2,ℝ))*C) • z = τ +ᵥ z at hShift
  let a := d
  let b := σ⁻¹*d
  let F (e : Δ) := inFrame P ((d*e⁻¹:Δ):SL(2,ℝ))
  let N := inFrame P (σ:SL(2,ℝ))
  have hAct (e : Δ) (u : ℍ) : F e • (P⁻¹ • u) = τ +ᵥ (M e • u) := by
    rw [←hShift,←mul_smul,←mul_smul]
    congr 1
    simp only [F,M,inFrame,Subgroup.coe_mul,Subgroup.coe_inv]
    group
  have hHeight (e : Δ) (u : ℍ) : (F e • (P⁻¹ • u)).im = (M e • u).im := by
    rw [hAct,UpperHalfPlane.vadd_im]
  have hF₀ : F a = 1 := by simp [F,a,inFrame]
  have hF₁ : F b = N := by
    have h : d*b⁻¹ = σ := by dsimp only [b]; group
    dsimp only [F,N]
    rw [h]
  have hInv : P⁻¹ • Z = q := inv_smul_smul _ _
  have hS₀ : (M a • Z).im = q.im := by
    rw [←hHeight,hF₀,hInv,one_smul]
  have hS₁ : (M b • Z).im = q.im := by
    rw [←hHeight,hF₁,hInv]
    exact hTie
  have hAll (e : Δ) : (M e • Z).im ≤ q.im := by
    rw [←hHeight,hInv]
    exact hCell (d*e⁻¹)
  refine ⟨a,b,?_,hS₀,hS₁,hAll⟩
  intro hSame
  let p := R.cusps.atlas.generator (R.cusps.labels i)
  have hp := atlas_generator_primitive Δ R.cusps.atlas (R.cusps.labels i)
  have hForm := atlas_generator_signed_frame Δ R.cusps.atlas (R.cusps.labels i)
  have hDecor : originKleinDecoration (M a) = originKleinDecoration (M b) :=
    originKleinDeckDecoration_eq_of_same_pole Δ C p hp hForm a b hSame
  have hSameHeight (u : ℍ) : (M a • u).im = (M b • u).im := by
    have he := origin_horocycle_inverse_height_klein (M a) u
    rw [hDecor,hSame,←origin_horocycle_inverse_height_klein] at he
    exact inv_injective (by simpa only [one_div] using he)
  have hPreserves (u : ℍ) : (N • u).im = u.im := by
    have he := hSameHeight (P • u)
    rw [←hHeight a,←hHeight b,hF₀,hF₁,inv_smul_smul,one_smul] at he
    exact he.symm
  obtain ⟨p',hp',hForm'⟩ := finiteOriginUnitFrame_primitive t R
  have hNot : σ ∉ Subgroup.zpowers p' := by
    rintro ⟨n,hn⟩
    change p'^n = σ at hn
    have hShape := signed_inFrame_zpow_in_cusp_frame P (p':SL(2,ℝ)) 1 one_ne_zero hForm' n
    rw [←Subgroup.coe_zpow,hn,mul_one] at hShape
    have hz : inFrame P (σ:SL(2,ℝ)) 1 0 = 0 := by
      rcases hShape with he | he
      · exact (congrArg (fun A : SL(2,ℝ) => A 1 0) he).trans rfl
      · exact (congrArg (fun A : SL(2,ℝ) => A 1 0) he).trans (by
          change -(0:ℝ) = 0
          exact neg_zero)
    exact hσ hz
  let u : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  have hB := actual_unit_cusp_other_translate_height Δ P p' σ hp' hForm' hNot u
  change (N • u).im ≤ u.im⁻¹ at hB
  rw [hPreserves] at hB
  norm_num [u] at hB

/-- The support of any actual finite red point satisfies the hypotheses
of the true cubic/ordinary-side classification, with no additional
geometric input at that point. -/
theorem actual_root_red_point_nearest_support_data (t : StrictFiniteTree 0)
    (R : FiniteRealization t.val) (q : ℍ) :
    let Δ := R.cusps.lift.group
    let P := finiteOriginUnitFrame t R
    let i : Fin (t.val.1.numLeaves+2) := ⟨t.val.1.numLeaves+1,by omega⟩
    let C := R.cusps.atlas.scaling (R.cusps.labels i)
    let M (e : Δ) := C⁻¹*((e⁻¹:Δ):SL(2,ℝ))
    let h := 1/q.im
    let X := originKleinSupportPlane (P • q) h
    q ∈ frontier (originHeightCell Δ P) →
    ∃ a b : Δ, originKleinPole (M a) ≠ originKleinPole (M b) ∧
      (∀ e : Δ, originKleinDecoration (M e) ≤ X (originKleinPole (M e))) ∧
      X (originKleinPole (M a)) = originKleinDecoration (M a) ∧
      X (originKleinPole (M b)) = originKleinDecoration (M b) := by
  intro Δ P i C M h X hRed
  obtain ⟨a,b,hNe,ha,hb,hMax⟩ := actual_root_red_point_has_distinct_maximal_sites t R q hRed
  have hh : 0 < h := one_div_pos.mpr q.im_pos
  refine ⟨a,b,hNe,fun e => ?_,?_,?_⟩
  · exact (originKleinDecoration_le_support_iff (M e) (P • q) hh).mpr
      (one_div_le_one_div_of_le (UpperHalfPlane.im_pos _) (hMax e))
  · exact (originKleinSupportPlane_eq_decoration_iff (M a) (P • q) hh).mpr (congrArg (1/·) ha)
  · exact (originKleinSupportPlane_eq_decoration_iff (M b) (P • q) hh).mpr (congrArg (1/·) hb)

end WP.V5.Brownian.BC
