import Papers.WP.Proof.Spectral.RegularizedVariationComponents.EisensteinHeightProper
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.WidthOneResidue
import Papers.WP.Proof.Local.ConformalWitness.AnchoredHull.GreenHarnack
import Mathlib.Topology.Connected.Clopen

/-! The simultaneous zero-residue alternative is impossible. Its actual
height sum would attain a minimum, and its positive harmonic approximants
force that minimum to propagate to the entire hyperbolic plane. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
open scoped MatrixGroups UpperHalfPlane Topology ENNReal BigOperators

namespace WP.V5.Stage1.RegularizedHeat.ResidualEndpoint

open Set Filter MeasureTheory Metric InnerProductSpace
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Local.ConformalWitness.AnchoredHull

variable (Γ : Subgroup SL(2, ℝ)) (C : Cusps.CuspAtlas Γ)

private def complexHeight (i : HeightIndex Γ C) (z : ℂ) : ℝ :=
  (mobiusComplex ((C.scaling i.1)⁻¹ * ((i.2.out : Γ) : SL(2, ℝ))) z).im

private theorem complexHeight_coe (i : HeightIndex Γ C) (z : ℍ) :
    complexHeight Γ C i (z : ℂ) = eisensteinCosetHeight Γ C i.1 z i.2 := by
  have hz : UpperHalfPlane.ofComplex (z : ℂ) = z :=
    (UpperHalfPlane.ofComplex_apply_of_im_pos z.im_pos).trans (by cases z; rfl)
  simp only [complexHeight,mobiusComplex,hz,mul_smul,eisensteinCosetHeight,UpperHalfPlane.coe_im]

private theorem complexHeight_harmonic_at (i : HeightIndex Γ C) (z : ℍ) :
    HarmonicAt (complexHeight Γ C i) (z : ℂ) := by
  let P : SL(2, ℝ) := (C.scaling i.1)⁻¹ * ((i.2.out : Γ) : SL(2, ℝ))
  have h : AnalyticAt ℂ (mobiusComplex P) (z : ℂ) :=
    UpperHalfPlane.analyticAt_smul (g := Matrix.SpecialLinearGroup.mapGL ℝ P) (by simp) z
  exact h.harmonicAt_im

set_option maxHeartbeats 1000000 in
-- The minimum principle is applied to the actual sum of harmonic cusp heights.
private theorem constant_near_total_height_minimum
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (o : ℍ) (hMin : ∀ z : ℍ, totalEisensteinHeight Γ C o ≤ totalEisensteinHeight Γ C z) :
    ∀ᶠ z : ℍ in 𝓝 o, totalEisensteinHeight Γ C z = totalEisensteinHeight Γ C o := by
  let X := UpperHalfPlane.coe '' ball o (1 : ℝ)
  have hOpen : IsOpen X := UpperHalfPlane.isOpenEmbedding_coe.isOpenMap _ isOpen_ball
  obtain ⟨R,hR,hBall⟩ := Metric.isOpen_iff.mp hOpen (o : ℂ) ⟨o,mem_ball_self zero_lt_one,rfl⟩
  let r := R/2
  have hr : 0 < r := half_pos hR
  have hrX : closedBall (o : ℂ) r ⊆ X := (closedBall_subset_ball (half_lt_self hR)).trans hBall
  let F := fun z : ℂ => ∑' i : HeightIndex Γ C, complexHeight Γ C i z
  have hCo (w : ℍ) : F (w : ℂ) = totalEisensteinHeight Γ C w :=
    tsum_congr (fun i => complexHeight_coe Γ C i w)
  have hTerm (i : HeightIndex Γ C) :
      HarmonicOnNhd (complexHeight Γ C i) (closedBall (o : ℂ) r) := by
    intro z hz
    obtain ⟨w,_,rfl⟩ := hrX hz
    exact complexHeight_harmonic_at Γ C i w
  have hBound (i : HeightIndex Γ C) (z : ℂ) (hz : z ∈ closedBall (o : ℂ) r) :
      ‖complexHeight Γ C i z‖ ≤ Real.exp 1 * eisensteinCosetHeight Γ C i.1 o i.2 := by
    obtain ⟨w,hw,rfl⟩ := hrX hz
    rw [complexHeight_coe,Real.norm_of_nonneg (eisensteinCosetHeight_pos Γ C i.1 w i.2).le,mul_comm]
    exact (eisensteinCosetHeight_le Γ C i.1 w o i.2).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mem_ball.mp hw).le) (eisensteinCosetHeight_pos Γ C i.1 o i.2).le)
  have hUniform : TendstoUniformlyOn
      (fun s : Finset (HeightIndex Γ C) => fun z => ∑ i ∈ s, complexHeight Γ C i z)
      F atTop (closedBall (o : ℂ) r) :=
    tendstoUniformlyOn_tsum ((total_eisenstein_height_summable Γ C hs o).mul_left _) hBound
  have hNonneg (z : ℂ) (hz : z ∈ closedBall (o : ℂ) r) : F (o : ℂ) ≤ F z := by
    obtain ⟨w,_,rfl⟩ := hrX hz
    rw [hCo,hCo]
    exact hMin w
  have hSum (s : Finset (HeightIndex Γ C)) (y : ℂ) (hy : y ∈ closedBall (o : ℂ) r) :
      HarmonicAt (fun v => ∑ i ∈ s, complexHeight Γ C i v) y := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact harmonicAt_const _
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hTerm a y hy).add ih
  have hFlat (z : ℂ) (hz : z ∈ ball (o : ℂ) (r/2)) : F z ≤ F (o : ℂ) := by
    by_contra! h
    let ε := (F z-F (o : ℂ))/7
    have hε : 0 < ε := div_pos (sub_pos.mpr h) (by norm_num)
    obtain ⟨s,hApprox⟩ := (tendstoUniformlyOn_iff.mp hUniform ε hε).exists
    let S (y : ℂ) := ∑ i ∈ s, complexHeight Γ C i y
    have hError (y : ℂ) (hy : y ∈ closedBall (o : ℂ) r) : |F y-S y| < ε :=
      by simpa only [Real.dist_eq] using hApprox y hy
    let v (y : ℂ) := S y - F (o : ℂ) + ε
    have hvHar : HarmonicOnNhd v (closedBall (o : ℂ) r) := fun y hy =>
      ((hSum s y hy).sub (harmonicAt_const _)).add (harmonicAt_const _)
    have hvGe (y : ℂ) (hy : y ∈ sphere (o : ℂ) r) : 0 ≤ v y := by
      have hy' := sphere_subset_closedBall hy
      have hB := (abs_lt.mp (hError y hy')).2
      dsimp [v]
      linarith only [hB,hNonneg y hy']
    have hV := (harmonic_half_disk_harnack hr hvHar hvGe hz).2
    have h0 := (abs_lt.mp (hError (o : ℂ) (mem_closedBall_self hr.le))).1
    have hz' : z ∈ closedBall (o : ℂ) r :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (half_le_self hr.le))) hz
    have hzE := (abs_lt.mp (hError z hz')).2
    dsimp [v,ε] at hV h0 hzE
    linarith only [hV,h0,hzE,h]
  have hNear : ∀ᶠ z : ℍ in 𝓝 o, (z : ℂ) ∈ ball (o : ℂ) (r/2) :=
    UpperHalfPlane.continuous_coe.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hr))
  filter_upwards [hNear] with z hz
  exact le_antisymm (by rw [←hCo z,←hCo o]; exact hFlat _ hz) (hMin z)

set_option maxHeartbeats 1000000 in
-- The local minimum principle is propagated on the connected original quotient.
private theorem constant_of_total_height_minimum
    (hs : ∀ (a : Fin C.count) (z : ℍ), Summable (eisensteinCosetHeight Γ C a z))
    (o : ℍ) (hMin : ∀ z : ℍ, totalEisensteinHeight Γ C o ≤ totalEisensteinHeight Γ C z) (z : ℍ) :
    totalEisensteinHeight Γ C z = totalEisensteinHeight Γ C o := by
  let L := {w : ℍ | totalEisensteinHeight Γ C w = totalEisensteinHeight Γ C o}
  have hClosed : IsClosed L :=
    isClosed_eq (continuous_total_eisenstein_height Γ C hs) continuous_const
  have hOpen : IsOpen L := by
    apply isOpen_iff_mem_nhds.mpr
    intro w hw
    have hW : totalEisensteinHeight Γ C w = totalEisensteinHeight Γ C o := hw
    have hm (y : ℍ) : totalEisensteinHeight Γ C w ≤ totalEisensteinHeight Γ C y := by
      rw [hW]
      exact hMin y
    filter_upwards [constant_near_total_height_minimum Γ C hs w hm] with y hy
    exact hy.trans hW
  have hAll := IsClopen.eq_univ ⟨hClosed,hOpen⟩ (show L.Nonempty from ⟨o,rfl⟩)
  change z ∈ L
  rw [hAll]
  exact mem_univ _

variable [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)

set_option maxHeartbeats 1000000 in
-- The residue follows from the incompatible minimum and unboundedness of the same height sum.
/-- On any original finite-area surface with an actual cusp, each
width-one scattering entry has the literal original constant-mode residue. -/
theorem actual_scattering_width_one_endpoint_residue
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hC : 0 < C.count) (i a : Fin C.count) :
    Tendsto (fun s : ℂ => (s-1)*scatteringMatrix Γ C E s i a)
      (𝓝[≠] (1 : ℂ)) (𝓝 (((OrbitSurface.area Γ univ).toReal : ℂ)⁻¹)) := by
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  obtain ⟨c,hRes,hMatrix,hEnd⟩ := actual_width_one_residue_coefficients Γ C E hE hf hG
  obtain ⟨hZero,_⟩ | hNormal := hEnd
  · have hs (j : Fin C.count) (z : ℍ) : Summable (eisensteinCosetHeight Γ C j z) :=
      actual_coset_height_summable_of_zero_residue Γ C E hE j
        (by simpa only [hZero j] using hRes j) z
    obtain ⟨o,hMin⟩ := total_eisenstein_height_attains_minimum Γ C E hE hs
    obtain ⟨z,hGrowth⟩ := total_eisenstein_height_unbounded Γ C hs hC (totalEisensteinHeight Γ C o)
    rw [constant_of_total_height_minimum Γ C hs o hMin z] at hGrowth
    exact (lt_irrefl _ hGrowth).elim
  · simpa only [hNormal a] using hMatrix i a

set_option maxHeartbeats 1000000 in
-- The one-cusp case specializes the exact residue to its scalar determinant.
/-- With a single actual cusp the width-one matrix entry is already the
determinant, so the constant-mode pole cannot cancel. -/
theorem actual_one_cusp_determinant_endpoint_pole
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hC : C.count = 1) :
    meromorphicOrderAt (scatteringDeterminant Γ C E) (1 : ℂ) < 0 := by
  let i : Fin C.count := ⟨0,by omega⟩
  let : Unique (Fin C.count) := ⟨⟨i⟩,fun j => Fin.ext (by
    have hj := j.isLt
    change j.val = 0
    omega)⟩
  have hDet (s : ℂ) : scatteringDeterminant Γ C E s = scatteringMatrix Γ C E s i i := by
    change (scatteringMatrix Γ C E s).det = scatteringMatrix Γ C E s default default
    exact Matrix.det_unique _
  have hM := actual_scattering_width_one_endpoint_residue Γ C E hE hf (by omega) i i
  have hD : Tendsto (fun s : ℂ => (s-1)*scatteringDeterminant Γ C E s)
      (𝓝[≠] (1 : ℂ)) (𝓝 (((OrbitSurface.area Γ univ).toReal : ℂ)⁻¹)) := by
    simpa only [hDet] using hM
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  obtain ⟨_,_,_,_,_,_,hEnd,hPole⟩ := actual_zero_scattering_bordered_residue Γ C E hE hf hG
  have hArea : 0 < (OrbitSurface.area Γ univ).toReal :=
    ENNReal.toReal_pos (CompleteFiniteType.actual_area_positive Γ).ne' hf
  exact hPole.mpr
    ((tendsto_nhds_unique hEnd hD) ▸ inv_ne_zero (Complex.ofReal_ne_zero.mpr hArea.ne'))

end WP.V5.Stage1.RegularizedHeat.ResidualEndpoint
