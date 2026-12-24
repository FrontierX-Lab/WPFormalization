import Papers.WP.Proof.Spectral.PattersonSullivan.CenterRadialKernel
import Papers.WP.Proof.Spectral.Hecke.Poincare.SeparatedOrbitSeries
import Papers.WP.Proof.Spectral.Hecke.Poincare.SurfaceSeriesComparison
import Papers.WP.Proof.Spectral.Joint.LiftCompatibility
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The same original PSL convergence abscissa computed on the genuine
free SL lift, and the positive automorphic periodization of the radial kernel. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Filter Set Metric
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.Spectral.PattersonSullivan
open WP.V5.Local WP.V5.Local.Representation WP.V5.Spectral.HeckePoincareProof
open WP.Geometry.HyperbolicModel

def liftPoincareConverges (G : Subgroup SL(2,ℝ)) (s : ℝ) : Prop :=
  Summable (fun g : G => Real.exp (-s*dist UpperHalfPlane.I (g • UpperHalfPlane.I)))

theorem liftPoincareConverges_iff (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (s : ℝ) :
    liftPoincareConverges l.group s ↔ surfacePoincareConverges Γ s := by
  unfold surfacePoincareConverges liftPoincareConverges
  rw [← l.equivalence.toEquiv.summable_iff]
  change Summable (fun g : l.group => Real.exp (-s*dist UpperHalfPlane.I (g • UpperHalfPlane.I))) ↔
    Summable (fun g : l.group => Real.exp (-s*dist UpperHalfPlane.I ((l.equivalence g : PSL2) • UpperHalfPlane.I)))
  simp only [WP.V5.Task2.CriticalMoving.Joint.lift_action Γ l]
  rfl

theorem liftPoincareConverges_mono {G : Subgroup SL(2,ℝ)} {s t : ℝ}
    (hS : liftPoincareConverges G s) (hst : s ≤ t) : liftPoincareConverges G t := by
  exact hS.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hst) dist_nonneg))

theorem liftPoincareConverges_gt_one (G : Subgroup SL(2,ℝ)) [DiscreteTopology G]
    [IsCancelSMul G ℍ] {s : ℝ} (hs : 1 < s) : liftPoincareConverges G s := by
  let o := UpperHalfPlane.I
  obtain ⟨r,hr,hsep⟩ := OrbitSurface.exists_ball_dist_lt_translate G o
  have hMover (g : G) (hg : g ≠ 1) : r ≤ dist o (g • o) := by
    by_contra! hgNear
    have hNear : g • o ∈ ball o r := by rwa [mem_ball,dist_comm]
    have hh := hsep (g • o) hNear o (mem_ball_self hr) g hg
    rw [dist_self] at hh
    exact hh.not_ge dist_nonneg
  have hAll (g h : G) (hne : g ≠ h) : r/2+r/2 ≤ dist (g • o) (h • o) := by
    have hne' : g⁻¹*h ≠ 1 := fun hEq => hne (inv_mul_eq_one.mp hEq)
    have h1 := hMover _ hne'
    calc
      _ = r := by ring
      _ ≤ dist o ((g⁻¹*h) • o) := h1
      _ = dist (g⁻¹ • (g • o)) (g⁻¹ • (h • o)) := by rw [mul_smul,inv_smul_smul]
      _ = _ := (OrbitSurface.isometry_action G g⁻¹).dist_eq _ _
  exact separated_orbit_exp_summable (fun g : G => g • o) (half_pos hr) hAll o hs

theorem surfaceCriticalExponent_eq_lift (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) :
    surfaceCriticalExponent Γ = sInf {s : ℝ | 0 ≤ s ∧ liftPoincareConverges l.group s} := by
  unfold surfaceCriticalExponent
  congr 1
  ext s
  simp only [Set.mem_ofPred_eq,liftPoincareConverges_iff Γ l]

theorem surfaceCriticalExponent_nonneg (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] : 0 ≤ surfaceCriticalExponent Γ := by
  rw [surfaceCriticalExponent_eq_lift Γ l]
  exact le_csInf ⟨2,⟨by norm_num,liftPoincareConverges_gt_one l.group (by norm_num)⟩⟩
    (fun _ hs => hs.1)

theorem surfaceCriticalExponent_le_one (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] : surfaceCriticalExponent Γ ≤ 1 := by
  by_contra! h
  obtain ⟨s,hs,hS⟩ := exists_between h
  have hs' : 0 ≤ s := by linarith
  have hc := csInf_le (s := {t : ℝ | 0 ≤ t ∧ liftPoincareConverges l.group t})
    ⟨0,fun _ ht => ht.1⟩ (show s ∈ _ from ⟨hs',liftPoincareConverges_gt_one l.group hs⟩)
  rw [← surfaceCriticalExponent_eq_lift Γ l] at hc
  exact hS.not_ge hc

theorem liftPoincareConverges_above (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ] {s : ℝ} (hs : surfaceCriticalExponent Γ < s) :
    liftPoincareConverges l.group s := by
  rw [surfaceCriticalExponent_eq_lift Γ l] at hs
  have hNE : {t : ℝ | 0 ≤ t ∧ liftPoincareConverges l.group t}.Nonempty :=
    ⟨2,⟨by norm_num,liftPoincareConverges_gt_one l.group (by norm_num)⟩⟩
  obtain ⟨t,ht,hts⟩ := exists_lt_of_csInf_lt hNE hs
  exact liftPoincareConverges_mono ht.2 hts.le

def orbitKernel (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℍ) : ℝ :=
  centeredKernel (g • UpperHalfPlane.I) s z

def orbitPotential (G : Subgroup SL(2,ℝ)) (s : ℝ) (z : ℍ) : ℝ :=
  ∑' g : G, orbitKernel G s g z

theorem orbitKernel_pos (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℍ) :
    0 < orbitKernel G s g z := by
  unfold orbitKernel
  rw [centeredKernel_eq]
  exact Real.rpow_pos_of_pos (Real.cosh_pos _) _

theorem orbitKernel_ball_bound (G : Subgroup SL(2,ℝ)) {s : ℝ} (hs : 0 ≤ s) {R : ℝ}
    (g : G) (z : ℍ) (hz : dist UpperHalfPlane.I z ≤ R) :
    orbitKernel G s g z ≤ ((2:ℝ)^s*Real.exp (s*R)) *
      Real.exp (-s*dist UpperHalfPlane.I (g • UpperHalfPlane.I)) := by
  let p := g • UpperHalfPlane.I
  have hd : dist UpperHalfPlane.I p ≤ R + dist p z := by
    have hh := dist_triangle UpperHalfPlane.I z p
    rw [dist_comm z p] at hh
    linarith
  have hE : Real.exp (-s*dist p z) ≤ Real.exp (s*R) * Real.exp (-s*dist UpperHalfPlane.I p) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hs (sub_nonneg.mpr hd)])
  exact (centeredKernel_comparison hs p z).2.trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hE (Real.rpow_nonneg two_pos.le _))

theorem orbitKernel_summable (G : Subgroup SL(2,ℝ)) {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) (z : ℍ) : Summable (fun g => orbitKernel G s g z) :=
  (hS.mul_left ((2:ℝ)^s*Real.exp (s*dist UpperHalfPlane.I z))).of_nonneg_of_le
    (fun g => (orbitKernel_pos G s g z).le)
    (fun g => orbitKernel_ball_bound G hs g z le_rfl)

theorem orbitPotential_pos (G : Subgroup SL(2,ℝ)) {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) (z : ℍ) : 0 < orbitPotential G s z := by
  have hh := orbitKernel_summable G hs hS z
  exact (orbitKernel_pos G s 1 z).trans_le
    ((hh.le_tsum 1 (fun g _ => (orbitKernel_pos G s g z).le)))

theorem orbitPotential_smul (G : Subgroup SL(2,ℝ)) (s : ℝ) (g : G) (z : ℍ) :
    orbitPotential G s (g • z) = orbitPotential G s z := by
  unfold orbitPotential
  rw [← (Equiv.mulLeft g).tsum_eq]
  refine tsum_congr fun h => ?_
  simp only [orbitKernel,centeredKernel_eq]
  change (Real.cosh (dist ((g*h) • UpperHalfPlane.I) (g • z)))^(-s) =
    (Real.cosh (dist (h • UpperHalfPlane.I) z))^(-s)
  rw [mul_smul,(OrbitSurface.isometry_action G g).dist_eq]

theorem orbitPotential_continuous (G : Subgroup SL(2,ℝ)) {s : ℝ} (hs : 0 ≤ s)
    (hS : liftPoincareConverges G s) : Continuous (orbitPotential G s) := by
  rw [continuous_iff_continuousAt]
  intro z
  let R := dist UpperHalfPlane.I z + 1
  let U := ball UpperHalfPlane.I R
  have hz : z ∈ U := by
    change dist z UpperHalfPlane.I < dist UpperHalfPlane.I z + 1
    rw [dist_comm z UpperHalfPlane.I]
    linarith
  have hC : ContinuousOn (orbitPotential G s) U := by
    unfold orbitPotential
    have hCont (g : G) : ContinuousOn (orbitKernel G s g) U := by
      have h : Continuous (fun z : ℍ => (Real.cosh (dist (g • UpperHalfPlane.I) z))^(-s)) :=
        ((Real.continuous_cosh.comp (continuous_const.dist continuous_id)).rpow_const
          (fun z => Or.inl (Real.cosh_pos _).ne'))
      exact h.continuousOn.congr (fun z _ => centeredKernel_eq _ _ _)
    refine continuousOn_tsum hCont (hS.mul_left ((2:ℝ)^s*Real.exp (s*R))) ?_
    intro g y hy
    rw [Real.norm_of_nonneg (orbitKernel_pos G s g y).le]
    exact orbitKernel_ball_bound G hs g y (by
      change dist y UpperHalfPlane.I < R at hy
      simpa only [dist_comm] using hy.le)
  exact (hC z hz).continuousAt (isOpen_ball.mem_nhds hz)

#print axioms liftPoincareConverges_above
#print axioms orbitPotential_pos
#print axioms orbitPotential_smul
#print axioms orbitPotential_continuous

end WP.V5.Spectral.PattersonSullivan
