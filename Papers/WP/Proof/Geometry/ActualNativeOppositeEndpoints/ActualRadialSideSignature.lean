import Papers.WP.Proof.Geometry.ActualNativeCoreTrace.ActualNativeCoreMeanTrace
import Papers.WP.Proof.Topology.ActualFiniteCutSideCatalogEquivalence

/-! The original catalog side has the sign of the SAME physical radial
coordinate. An actual inward outer band therefore determines its original
side uniquely; numerical period agreement is not used for this identification. -/

noncomputable section

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FermiCollar

open ClassicalTargets WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

theorem actual_cut_lift_radial_neg_iff (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (c : Classes.Primitive Gamma) (delta : Gamma) (x : ℍ) :
    boundaryAxisAffine (liftFrame Gamma c delta) (klein x) < 0 ↔
      (actualCutLiftFermiChart Gamma c delta x).1 < 0 := by
  let e := actualCutLiftFermiChart Gamma c delta
  let p := e x
  let A := actualCutLiftFrame Gamma c delta
  have hA : liftFrame Gamma c delta = A := rfl
  have hx : x = A • fermiPoint p.1 (Classes.length Gamma c * p.2) := by
    rw [← actualCutLiftFermiChart_symm_frame Gamma c delta p]
    exact (e.symm_apply_apply x).symm
  change boundaryAxisAffine (liftFrame Gamma c delta) (klein x) < 0 ↔ p.1 < 0
  rw [boundaryAffine_neg_iff, hA, hx, inv_smul_smul]
  change Real.exp (Classes.length Gamma c * p.2) * Real.sinh p.1 / Real.cosh p.1 < 0 ↔
    p.1 < 0
  have hp : 0 < Real.exp (Classes.length Gamma c * p.2) / Real.cosh p.1 :=
    div_pos (Real.exp_pos _) (Real.cosh_pos _)
  rw [show Real.exp (Classes.length Gamma c * p.2) * Real.sinh p.1 / Real.cosh p.1 =
    (Real.exp (Classes.length Gamma c * p.2) / Real.cosh p.1) * Real.sinh p.1 by ring]
  constructor
  · intro h
    apply Real.sinh_neg_iff.mp
    by_contra hn
    exact (mul_nonneg hp.le (le_of_not_gt hn)).not_gt h
  · intro h
    exact mul_neg_of_pos_of_neg hp (Real.sinh_neg_iff.mpr h)

theorem actual_inward_band_catalog_sign (Gamma : Subgroup SL(2, ℝ))
    [DiscreteTopology Gamma] [IsCancelSMul Gamma ℍ]
    (F : Finset (Classes.Primitive Gamma)) (z : ℍ) (hz : z ∈ cutOpen Gamma F)
    (c : Classes.Primitive Gamma) (hc : c ∈ F) (delta : Gamma)
    (lo hi R r : ℝ) (hR : 0 < R)
    (hside : (lo = R ∧ hi = R + 1 ∧ r = R) ∨
      (lo = -(R + 1) ∧ hi = -R ∧ r = -R))
    (hband : (actualCutLiftFermiChart Gamma c delta).symm ''
      (Ioo lo hi ×ˢ (univ : Set ℝ)) ⊆ interior (pieceDomain Gamma F z)) :
    r = if cutLiftSide Gamma z c delta then -R else R := by
  let e := actualCutLiftFermiChart Gamma c delta
  let w := e.symm (lo + 1 / 2, 0)
  have hlen : hi = lo + 1 := by rcases hside with ⟨hlo, hhi, _⟩ | ⟨hlo, hhi, _⟩ <;> linarith
  have hw : w ∈ cutComponent Gamma F z := by
    rw [← pieceDomain_interior_eq_component Gamma F z hz]
    apply hband
    refine ⟨(lo + 1 / 2, 0), ⟨?_, mem_univ _⟩, rfl⟩
    rw [hlen]
    constructor <;> norm_num
  have hwr : (e w).1 = lo + 1 / 2 := by simp only [w, Homeomorph.apply_symm_apply]
  have hzC : z ∈ pieceDomain Gamma F z := subset_closure (mem_cutComponent Gamma F z hz)
  have hz0 := actual_caller_radial_ne_zero Gamma F z c hc delta z (mem_cutComponent Gamma F z hz)
  rcases hside with ⟨hlo, _hhi, hr⟩ | ⟨hlo, _hhi, hr⟩
  · have hpos : 0 < (e w).1 := by rw [hwr, hlo]; linarith
    have hzpos := actual_closed_caller_radial_nonneg Gamma F z c hc delta w hw hpos z hzC
    have hs : cutLiftSide Gamma z c delta = false := by
      unfold cutLiftSide
      apply decide_eq_false
      intro h
      exact (not_lt_of_ge hzpos) ((actual_cut_lift_radial_neg_iff Gamma c delta z).mp h)
    rw [hs]
    exact hr
  · have hneg : (e w).1 < 0 := by rw [hwr, hlo]; linarith
    have hzn := actual_closed_caller_radial_nonpos Gamma F z c hc delta w hw hneg z hzC
    have hzl : (e z).1 < 0 := lt_of_le_of_ne hzn hz0
    have hs : cutLiftSide Gamma z c delta = true := by
      unfold cutLiftSide
      exact decide_eq_true ((actual_cut_lift_radial_neg_iff Gamma c delta z).mpr hzl)
    rw [hs]
    exact hr

end WP.V5.Stage1.FermiCollar
