import Papers.WP.Proof.Geometry.Classical.ParabolicCoreTail
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Geometry.CuspClassDeformations

/-! Uniform depth for the actual parabolic horoballs in the original axis hull. -/

noncomputable section

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.FGCore

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicCollar WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.V5.Stage1.ParabolicCoreTailClassical

/-- Every complete hyperbolic geodesic approaches a finite ideal endpoint
in the upper half-plane and has points at arbitrarily small height. -/
theorem conjugateAxis_has_small_height (A : SL(2, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, (A • axis t).im < ε := by
  by_cases hd : A 1 1 = 0
  · have hc : A 1 0 ≠ 0 := by
      intro hc
      have hdet := A.property
      rw [Matrix.det_fin_two, hd, hc, mul_zero, mul_zero, sub_zero] at hdet
      exact zero_ne_one hdet
    have hcsq : 0 < (A 1 0) ^ 2 := sq_pos_of_ne_zero hc
    let E := 2 / (ε * (A 1 0)^2)
    have hE : 0 < E := div_pos (by norm_num) (mul_pos hε hcsq)
    refine ⟨Real.log E,?_⟩
    rw [smul_axis_im, Real.exp_log hE, hd, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [div_lt_iff₀ (mul_pos hcsq (sq_pos_of_pos hE))]
    have hEq : ε * (A 1 0)^2 * E = 2 := by
      dsimp [E]
      field_simp [hε.ne',hc]
    calc
      E < 2 * E := by linarith
      _ = ε * ((A 1 0)^2 * E^2) := by
        rw [← hEq]
        ring
  · have hdsq : 0 < (A 1 1)^2 := sq_pos_of_ne_zero hd
    let E := ε * (A 1 1)^2 / 2
    have hE : 0 < E := div_pos (mul_pos hε hdsq) (by norm_num)
    refine ⟨Real.log E,?_⟩
    rw [smul_axis_im,Real.exp_log hE]
    have hden : 0 < (A 1 0)^2 * E^2 + (A 1 1)^2 :=
      add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hdsq
    rw [div_lt_iff₀ hden]
    have hle : ε * (A 1 1)^2 ≤ ε * ((A 1 0)^2 * E^2 + (A 1 1)^2) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
        (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hε.le
    exact (half_lt_self (mul_pos hε hdsq)).trans_le hle

/-- The complete original axis hull contains the height-`|q|` horoball in
every real signed parabolic frame. -/
theorem framed_parabolic_horoball_subset_core
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬IsCyclic Γ) (γ : l.group)
    (P : SL(2, ℝ)) (q : ℝ) (hq : q ≠ 0)
    (hform : inFrame P γ = unipotent q ∨ inFrame P γ = -unipotent q)
    (z : ℍ) (hz : |q| < z.im) : P • z ∈ coreDomain Γ := by
  let : DiscreteTopology l.group := CoherentLift.lift_discrete Γ l
  let : IsCancelSMul l.group ℍ := CoherentLift.lift_free Γ l
  have hncSL : ¬IsCyclic l.group := fun h => hnc (l.equivalence.isCyclic.mp h)
  obtain ⟨δ,hδ⟩ := exists_actual_hyperbolic_of_noncyclic l.group hncSL
  let g := l.equivalence δ
  let Q := Classification.conjugator δ.val hδ
  let a := conjugateAxis Q
  have hTrans (t : ℝ) : (g : PSL2) • a t = a (t + translationLength δ.val) := by
    change (l.equivalence δ).val • a t = _
    rw [← l.projects δ]
    exact Classification.hyperbolicAxis_translates δ.val hδ t
  have hLine : range a ⊆ coreDomain Γ := by
    have hi : Isometry a := isometry_conjugateAxis Q
    have hlen := Classification.translationLength_pos δ.val hδ
    rw [← axisSet_eq_range g.val a hi (translationLength δ.val) hlen hTrans]
    exact axisSet_subset_core Γ g.val g.property ⟨a,hi,_,hlen,hTrans⟩
  obtain ⟨t,ht⟩ := conjugateAxis_has_small_height (P⁻¹ * Q) (sub_pos.mpr hz)
  let C : Set ℍ := (fun w : ℍ => P • w) ⁻¹' coreDomain Γ
  let p := P⁻¹ • a t
  have hp : p ∈ C := by
    change P • (P⁻¹ • a t) ∈ coreDomain Γ
    rw [smul_inv_smul]
    exact hLine (mem_range_self t)
  have hpSmall : p.im < z.im - |q| := by
    simpa only [p,a,conjugateAxis,mul_smul] using ht
  have hConv : GeodesicallyConvex C := geodesicallyConvex_smul_preimage
    (coreDomain Γ) (coreDomain_convex Γ) P
  have hInv (k : ℤ) : ((k : ℝ) * q) +ᵥ p ∈ C := by
    have hPower : inFrame P ((γ : SL(2, ℝ)) ^ k) = (inFrame P γ) ^ k := by
      change P⁻¹ * ((γ : SL(2, ℝ)) ^ k) * P = (P⁻¹ * (γ : SL(2, ℝ)) * P) ^ k
      simpa [MulAut.conj_apply] using map_zpow (MulAut.conj P⁻¹) (γ : SL(2, ℝ)) k
    have hAct := zpow_horizontal_action (inFrame P γ) q
      (signed_unipotent_action _ _ hform) k p
    change P • (((k : ℝ) * q) +ᵥ p) ∈ coreDomain Γ
    rw [← hAct, ← hPower]
    have hConj : P * inFrame P ((γ : SL(2, ℝ)) ^ k) = ((γ : SL(2, ℝ)) ^ k) * P := by
      simp only [inFrame]
      group
    rw [← mul_smul,hConj,mul_smul]
    have h := core_invariant Γ l (γ ^ k) (P • p) hp
    change ((γ ^ k : l.group) : SL(2, ℝ)) • (P • p) ∈ coreDomain Γ at h
    simpa only [Subgroup.coe_zpow] using h
  have hLattice (k : ℤ) : ((k : ℝ) * |q|) +ᵥ p ∈ C := by
    by_cases h : 0 ≤ q
    · simpa only [abs_of_nonneg h] using hInv k
    · simpa only [abs_of_nonpos (le_of_not_ge h), Int.cast_neg, neg_mul, mul_neg] using hInv (-k)
  exact mem_convex_of_horizontal_lattice C hConv p (abs_pos.mpr hq) hLattice z (by linarith)

/-- All actual closed deep cusp tails at a uniform displacement depth
are contained in the projected original convex core. -/
theorem original_core_contains_closed_cusp_tails
    (Γ : Subgroup PSL2) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (l : SL2Lift Γ) (hnc : ¬IsCyclic Γ) {e : ℝ} (he : 0 < e) (hs : 2 * Real.sinh e < 1) :
    letI := CoherentLift.lift_discrete Γ l
    letI := CoherentLift.lift_free Γ l
    ∀ c : ParabolicCuspClass l.group,
      closure (cuspClassRegionAt l.group e c) ⊆ imageDomain l.group (coreDomain Γ) := by
  let := CoherentLift.lift_discrete Γ l
  let := CoherentLift.lift_free Γ l
  intro c
  let A := (cuspClassPrimitive l.group c).val
  let P := cuspClassFrame l.group c
  let q := cuspClassShift l.group c
  have hq : q ≠ 0 := cuspClassShift_ne_zero l.group c
  have hform := cuspClassFrame_form l.group c
  rw [cuspClassRegionAt_representative]
  change closure (OrbitSurface.projection l.group '' displacementRegion A e) ⊆ _
  rw [closure_cuspRegion l.group A P q hform hq e he]
  rintro _ ⟨z,hz,rfl⟩
  change dist z ((A : SL(2, ℝ)) • z) ≤ 2 * e at hz
  have hDepth := (parabolic_closed_displacement_coordinate_height P A q hform hq e he z).mp hz
  have hS : 0 < 2 * Real.sinh e := mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he)
  have hHeight : |q| / (2 * Real.sinh e) ≤ (P⁻¹ • z).im :=
    (Real.log_le_log_iff (div_pos (abs_pos.mpr hq) hS) (P⁻¹ • z).im_pos).mp hDepth
  have hAbs : |q| < |q| / (2 * Real.sinh e) := by
    rw [lt_div_iff₀ hS]
    exact (mul_lt_mul_of_pos_left hs (abs_pos.mpr hq)).trans_eq (mul_one _)
  have hCore := framed_parabolic_horoball_subset_core Γ l hnc A P q hq hform
      (P⁻¹ • z) (hAbs.trans_le hHeight)
  exact ⟨z,by simpa only [smul_inv_smul] using hCore,rfl⟩

end WP.V5.Stage1.FGCore
