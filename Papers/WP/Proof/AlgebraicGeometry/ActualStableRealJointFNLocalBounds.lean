import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNConnections

/-! Local bounds in frames and automatic control at every interior point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

open Pieces
local notation "Idx" => Index (families hr)
local notation "d₀" => WP.dimension g n


open ContinuousAlternatingMap

namespace Gauge

variable {hr} (G : Gauge hr) (L : Fin n → ℝ)

def Near (i : Idx) (p : V) : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ x in 𝓝 p, x ∈ smoothOpen hr i → ∃ A : V →L[ℝ] V,
    |A.det| * liouville (G.limit L i x) = 1 ∧
    ‖((smoothSlice hr L).val.val i x).compContinuousLinearMap A‖ ≤ B ∧
    ‖(extDeriv (G.form i) x).compContinuousLinearMap A‖ ≤ B ∧
    ‖(fderiv ℝ (G.height i) x).comp A‖ *
      ‖(G.form i x).compContinuousLinearMap A‖ ≤ B

def normalize (d : ℕ) (t : ℝ) : RealModel d →L[ℝ] RealModel d :=
  ((t⁻¹) ^ ((↑(2*d : ℕ) : ℝ)⁻¹)) • ContinuousLinearMap.id ℝ (RealModel d)

theorem normalize_det {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 < t) :
    |(normalize d t).det| * t = 1 := by
  change |LinearMap.det (((t⁻¹) ^ ((↑(2*d : ℕ) : ℝ)⁻¹)) •
    (LinearMap.id : RealModel d →ₗ[ℝ] RealModel d))| * t = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one]
  have h : Module.finrank ℝ (RealModel d) = 2 * d := by simp [RealModel]
  rw [h,Real.rpow_inv_natCast_pow (by positivity) (by omega),abs_of_pos (by positivity),
    inv_mul_cancel₀ ht.ne']

theorem near_smooth (hd : 0 < d₀) (i : Idx) {p : V} (hp : p ∈ smoothOpen hr i)
    (h : 0 < liouville (G.limit L i p)) : G.Near L i p := by
  have e := (smooth_open hr i).mem_nhds hp
  have hc := ((charts hr).C.smoothAt (smoothSlice hr L).val i hp.1).continuousAt
  have hu := (G.form_smooth i).contDiffAt e
  have hdv : ContinuousAt (extDeriv (G.form i)) p :=
    (alternatizeUncurryFinCLM (n := 1) ℝ V ℝ).continuous.continuousAt.comp
      (hu.continuousAt_fderiv (by simp))
  have hw : ContinuousAt (G.limit L i) p := (hc.add hdv).congr (by
    filter_upwards [e] with y hy
    exact (indicator_of_mem hy _).symm)
  let t (x : V) := liouville (G.limit L i x)
  have ht : ContinuousAt t p := (liouville_continuous _).continuousAt.comp hw
  let A (x : V) := normalize d₀ (t x)
  have hA : ContinuousAt A p :=
    ((ht.inv₀ h.ne').rpow_const (Or.inl (inv_ne_zero h.ne'))).smul continuousAt_const
  have b₁ := (continuous_compContinuousLinearMapCLM.continuousAt.comp hA).clm_apply hc
  have b₂ := (continuous_compContinuousLinearMapCLM.continuousAt.comp hA).clm_apply hdv
  have b₃ := ((((G.height_smooth i).contDiffAt e).continuousAt_fderiv (by simp)).clm_comp hA).norm
  have b₄ := (continuous_compContinuousLinearMapCLM.continuousAt.comp hA).clm_apply hu.continuousAt
  let b (x : V) := ‖((smoothSlice hr L).val.val i x).compContinuousLinearMap (A x)‖ +
    ‖(extDeriv (G.form i) x).compContinuousLinearMap (A x)‖ +
    ‖(fderiv ℝ (G.height i) x).comp (A x)‖ *
      ‖(G.form i x).compContinuousLinearMap (A x)‖
  have hb : ContinuousAt b p := (b₁.norm.add b₂.norm).add (b₃.mul b₄.norm)
  refine ⟨b p + 1,by unfold b; positivity,?_⟩
  filter_upwards [ht.eventually (lt_mem_nhds h),hb.eventually
    (gt_mem_nhds (lt_add_one (b p)))] with x hx hbx
  intro _
  refine ⟨A x,normalize_det hd hx,?_,?_,?_⟩
  all_goals
    apply le_trans _ (le_of_lt hbx)
    unfold b
    first
    | exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
    | exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
    | exact le_add_of_nonneg_left (by positivity)

end Gauge
end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
