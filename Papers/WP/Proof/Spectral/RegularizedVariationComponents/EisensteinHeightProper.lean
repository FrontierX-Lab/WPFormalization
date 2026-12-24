import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinEndpointSummability
import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.Mobius
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! If all actual height sums converged at one, their finite sum would
descend to a proper function on the original finite-cusp quotient. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory Metric WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal

variable (Γ : Subgroup SL(2, ℝ)) (C : Cusps.CuspAtlas Γ)
  (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

abbrev HeightIndex := Σ a : Fin C.count, CuspCosets Γ C a

def totalEisensteinHeight (z : ℍ) : ℝ :=
  ∑' i : HeightIndex Γ C, eisensteinCosetHeight Γ C i.1 z i.2

theorem total_eisenstein_height_summable
    (h : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z)) (z : ℍ) :
    Summable (fun i : HeightIndex Γ C => eisensteinCosetHeight Γ C i.1 z i.2) := by
  exact (summable_sigma_of_nonneg (fun i => (eisensteinCosetHeight_pos Γ C i.1 z i.2).le)).mpr
    ⟨fun a => h a z,Summable.of_finite⟩

theorem total_eisenstein_height_pos
    (h : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (i : HeightIndex Γ C) (z : ℍ) :
    eisensteinCosetHeight Γ C i.1 z i.2 ≤ totalEisensteinHeight Γ C z :=
  (total_eisenstein_height_summable Γ C h z).le_tsum i
    (fun j _ => (eisensteinCosetHeight_pos Γ C j.1 z j.2).le)

set_option maxHeartbeats 900000 in
-- The two lifted representatives use the same original Eisenstein right limit.
private theorem total_height_eq_of_projection (hE : EisensteinIdentification Γ C E)
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (z w : ℍ) (hzw : OrbitSurface.projection Γ z = OrbitSurface.projection Γ w) :
    totalEisensteinHeight Γ C z = totalEisensteinHeight Γ C w := by
  unfold totalEisensteinHeight
  rw [(total_eisenstein_height_summable Γ C hs z).tsum_sigma,
    (total_eisenstein_height_summable Γ C hs w).tsum_sigma]
  apply tsum_congr
  intro a
  apply Complex.ofReal_injective
  have h₁ := actual_eisenstein_right_limit_of_height_summable Γ C E hE a z (hs a z)
  rw [hzw] at h₁
  exact tendsto_nhds_unique h₁
    (actual_eisenstein_right_limit_of_height_summable Γ C E hE a w (hs a w))

set_option maxHeartbeats 900000 in
-- The proof controls the original infinite sum uniformly near each point.
theorem continuous_total_eisenstein_height
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z)) :
    Continuous (totalEisensteinHeight Γ C) := by
  apply continuous_iff_continuousAt.mpr
  intro o
  have hBounds (q : HeightIndex Γ C) (z : ℍ) (hz : z ∈ ball o 1) :
      ‖eisensteinCosetHeight Γ C q.1 z q.2‖ ≤ Real.exp 1 * eisensteinCosetHeight Γ C q.1 o q.2 := by
    rw [Real.norm_of_nonneg (eisensteinCosetHeight_pos Γ C q.1 z q.2).le, mul_comm]
    exact (eisensteinCosetHeight_le Γ C q.1 z o q.2).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mem_ball.mp hz).le)
        (eisensteinCosetHeight_pos Γ C q.1 o q.2).le)
  have hc (q : HeightIndex Γ C) : Continuous (fun z : ℍ => eisensteinCosetHeight Γ C q.1 z q.2) :=
    UpperHalfPlane.continuous_im.comp ((isometry_smul ℍ (C.scaling q.1)⁻¹).continuous.comp
      (isometry_smul ℍ ((q.2.out : Γ) : SL(2, ℝ))).continuous)
  have hC := continuousOn_tsum (fun q => (hc q).continuousOn)
    ((total_eisenstein_height_summable Γ C hs o).mul_left (Real.exp 1)) hBounds
  exact (hC o (mem_ball_self zero_lt_one)).continuousAt (ball_mem_nhds _ zero_lt_one)

set_option maxHeartbeats 900000 in
-- The cusp estimate compares the actual height terms through the original deck matrices.
private theorem exists_cusp_height_factor
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (a : Fin C.count) :
    ∃ b : ℝ, 0 < b ∧ ∀ z : ℍ, b*z.im ≤ totalEisensteinHeight Γ C (C.scaling a • z) := by
  let q : CuspCosets Γ C a := Quotient.mk _ (1 : Γ)
  have hqRel : q.out ∈ MulAction.orbit (Subgroup.zpowers (C.generator a)) (1 : Γ) :=
    Quotient.exact (Quotient.out_eq q)
  obtain ⟨u,hu⟩ := hqRel
  change (u : Γ)*1 = q.out at hu
  have hq : q.out ∈ Subgroup.zpowers (C.generator a) := by
    rw [←hu,mul_one]
    exact u.property
  let P := C.scaling a
  let M : SL(2, ℝ) := P⁻¹ * ((q.out : Γ) : SL(2, ℝ)) * P
  let D := Matrix.SpecialLinearGroup.mapGL ℝ M
  have h10 : M.val 1 0 = 0 := by
    apply (C.stabilizer a q.out).mpr
    obtain ⟨m,hm⟩ := hq
    exact ⟨m,hm.symm⟩
  have hd : D.det.val = 1 := by simp [D]
  have hk (z : ℍ) : UpperHalfPlane.denom D (z : ℂ) =
    UpperHalfPlane.denom D (UpperHalfPlane.I : ℂ) := by
    unfold UpperHalfPlane.denom
    change (↑(M.val 1 0) : ℂ) * (z : ℂ) + ↑(M.val 1 1) = _
    simp [D,h10]
  let K := Complex.normSq (UpperHalfPlane.denom D (UpperHalfPlane.I : ℂ))
  have hK : 0 < K := Complex.normSq_pos.mpr (UpperHalfPlane.denom_ne_zero D UpperHalfPlane.I)
  refine ⟨K⁻¹,inv_pos.mpr hK,fun z => ?_⟩
  have hId : eisensteinCosetHeight Γ C a (C.scaling a • z) q = K⁻¹*z.im := by
    unfold eisensteinCosetHeight
    change (P⁻¹ • (((q.out : Γ) : SL(2, ℝ)) • (P • z))).im = _
    rw [←mul_smul,←mul_smul]
    change (D • z).im = _
    rw [UpperHalfPlane.im_smul_eq_div_normSq,hd,hk,abs_one,one_mul,div_eq_mul_inv,mul_comm]
  rw [←hId]
  exact total_eisenstein_height_pos Γ C hs ⟨a,q⟩ _

private abbrev BoundedCuspBand (a : Fin C.count) (Y : ℝ) :=
  Icc (0 : ℝ) 1 × Icc (C.height a) (max (C.height a) Y)

private def boundedCuspBandMap (a : Fin C.count) (Y : ℝ) (x : BoundedCuspBand Γ C a Y) :
    OrbitSurface Γ :=
  Cusps.horocyclePoint Γ (C.scaling a) x.1.val ⟨x.2.val,(C.height_pos a).trans_le x.2.property.1⟩

set_option maxHeartbeats 900000 in
-- The compactness proof parametrizes the actual bounded cusp band.
private theorem compact_bounded_cusp_band (a : Fin C.count) (Y : ℝ) :
    IsCompact (range (boundedCuspBandMap Γ C a Y)) := by
  apply isCompact_range
  apply (OrbitSurface.continuous_projection Γ).comp
  apply (continuous_const_smul (C.scaling a)).comp
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun x : BoundedCuspBand Γ C a Y =>
    (x.1.val : ℂ)+(x.2.val : ℂ)*Complex.I)
  fun_prop

set_option maxHeartbeats 900000 in
-- The projected sublevel set is covered by the compact core and bounded cusp bands.
/-- A simultaneous convergent endpoint would have a minimum on the original
surface. Each actual cusp leaves every bounded sublevel and the remainder
belongs to the same compact physical core. -/
theorem total_eisenstein_height_attains_minimum
    (hE : EisensteinIdentification Γ C E)
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z)) :
    ∃ o : ℍ, ∀ z : ℍ, totalEisensteinHeight Γ C o ≤ totalEisensteinHeight Γ C z := by
  let U (x : OrbitSurface Γ) := totalEisensteinHeight Γ C (OrbitSurface.representative Γ x)
  have hU (z : ℍ) : U (OrbitSurface.projection Γ z) = totalEisensteinHeight Γ C z :=
    total_height_eq_of_projection Γ C E hE hs _ _ (OrbitSurface.representative_rightInverse Γ _)
  have hC : Continuous U := by
    apply (OrbitSurface.isOpenQuotientMap_projection Γ).continuous_comp_iff.mp
    change Continuous (fun z => U (OrbitSurface.projection Γ z))
    simp only [hU]
    exact continuous_total_eisenstein_height Γ C hs
  have hFactors (a : Fin C.count) := exists_cusp_height_factor Γ C hs a
  choose b hb hBound using hFactors
  let x₀ := OrbitSurface.projection Γ UpperHalfPlane.I
  let Y (a : Fin C.count) := U x₀ / b a
  let K := C.core ∪ ⋃ a, range (boundedCuspBandMap Γ C a (Y a))
  have hCompact : IsCompact K :=
    C.compact_core.union (isCompact_iUnion (fun a => compact_bounded_cusp_band Γ C a (Y a)))
  have hSub (x : OrbitSurface Γ) (hx : U x ≤ U x₀) : x ∈ K := by
    by_cases hCore : x ∈ C.core
    · exact Or.inl hCore
    have hm : x ∈ univ \ C.core := ⟨mem_univ x,hCore⟩
    rw [C.exterior] at hm
    obtain ⟨a,y,hy⟩ := mem_iUnion.mp hm
    let p := Cusps.upperPoint y.val.1 ⟨y.val.2,(C.height_pos a).trans y.property.2⟩
    have hp : OrbitSurface.projection Γ (C.scaling a • p) = x := hy
    have hpim : p.im = y.val.2 := by simp [p,Cusps.upperPoint,UpperHalfPlane.im]
    have hY : y.val.2 ≤ Y a := by
      rw [←hp,hU] at hx
      apply (le_div_iff₀ (hb a)).mpr
      rw [mul_comm,←hpim]
      exact (hBound a p).trans hx
    let v : BoundedCuspBand Γ C a (Y a) :=
      (⟨y.val.1,y.property.1.1,y.property.1.2.le⟩,
        ⟨y.val.2,y.property.2.le,hY.trans (le_max_right _ _)⟩)
    exact Or.inr (mem_iUnion.mpr ⟨a,v,hy⟩)
  obtain ⟨x,hx,hMin⟩ := hCompact.exists_isMinOn ⟨x₀,hSub x₀ le_rfl⟩ hC.continuousOn
  obtain ⟨o,rfl⟩ := OrbitSurface.projection_surjective Γ x
  refine ⟨o,fun z => ?_⟩
  rw [←hU o,←hU z]
  by_cases hz : U (OrbitSurface.projection Γ z) ≤ U x₀
  · exact hMin (hSub _ hz)
  · exact (hMin (hSub x₀ le_rfl)).trans (le_of_not_ge hz)

set_option maxHeartbeats 900000 in
-- The original width-one coordinate gives the unbounded height along a cusp.
/-- A nonempty actual cusp atlas forces this original height sum to be
unbounded, by its own quotient identity coset in a single cusp. -/
theorem total_eisenstein_height_unbounded
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (hCusps : 0 < C.count) (K : ℝ) :
    ∃ z : ℍ, K < totalEisensteinHeight Γ C z := by
  let a : Fin C.count := ⟨0,hCusps⟩
  obtain ⟨b,hb,hGrowth⟩ := exists_cusp_height_factor Γ C hs a
  let y := (|K|+1)/b
  have hy : 0 < y := div_pos (by positivity) hb
  let z := Cusps.upperPoint 0 ⟨y,hy⟩
  have hZ : z.im = y := by simp [z,Cusps.upperPoint,UpperHalfPlane.im]
  refine ⟨C.scaling a • z,lt_of_lt_of_le ?_ (hGrowth z)⟩
  rw [hZ]
  change K < b*((|K|+1)/b)
  rw [←mul_div_assoc,mul_div_cancel_left₀ _ hb.ne']
  linarith [le_abs_self K]

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
