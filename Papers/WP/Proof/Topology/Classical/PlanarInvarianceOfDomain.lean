import Papers.WP.Proof.Topology.PlanarJordan
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homotopy.Lifting

/-!
# Ordinary planar invariance of domain

Normalize the image of a small disk boundary by the proved relative
Jordan–Schönflies theorem. A missing interior point would give a continuous
logarithm on the unit circle, by lifting through the exponential covering.
-/

noncomputable section
open Set Metric Topology
open scoped unitInterval

namespace WP.Topology.Classical.PlanarInvarianceOfDomain

private abbrev Disk := closedBall (0 : ℂ) 1

private def boundaryInclusion (z : Circle) : Disk :=
  ⟨z.val, by simpa only [mem_closedBall, dist_zero_right] using z.property.le⟩

private theorem continuous_boundaryInclusion : Continuous boundaryInclusion :=
  continuous_subtype_val.subtype_mk _

private theorem no_circle_log (L : C(Circle, ℂ))
    (hL : ∀ z, (L z).exp = (z : ℂ)) : False := by
  let lift₁ : ℝ → ℂ := fun t => L (Circle.exp t)
  let lift₂ : ℝ → ℂ := fun t => L 1 + (t : ℂ) * Complex.I
  have h₁ : Continuous lift₁ := L.continuous.comp Circle.exp.continuous
  have h₂ : Continuous lift₂ := by dsimp [lift₂]; fun_prop
  have hExp : (fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ lift₁ =
      (fun z : ℂ => (⟨z.exp, z.exp_ne_zero⟩ : {z : ℂ // z ≠ 0})) ∘ lift₂ := by
    funext t
    apply Subtype.ext
    change (L (Circle.exp t)).exp = (L 1 + (t : ℂ) * Complex.I).exp
    rw [hL, Complex.exp_add, hL]
    simp [Circle.coe_exp]
  have same : lift₁ = lift₂ := Complex.isCoveringMap_exp.eq_of_comp_eq h₁ h₂ hExp 0 (by
    simp [lift₁, lift₂])
  have finish := congrArg Complex.im (congrFun same (2 * Real.pi))
  simp [lift₁, lift₂, Complex.add_im, Complex.mul_im] at finish

private def clampDisk (z : ℂ) : Disk :=
  ⟨(max 1 ‖z‖)⁻¹ • z, by
    have hp : 0 < max 1 ‖z‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_eq_div]
    exact (div_le_one hp).mpr (le_max_right _ _)⟩

private theorem continuous_clampDisk : Continuous clampDisk := by
  apply Continuous.subtype_mk
  exact ((continuous_const.max continuous_norm).inv₀ (fun z =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) ‖z‖)))).smul continuous_id

private theorem clampDisk_circle (z : Circle) : clampDisk (z : ℂ) = boundaryInclusion z := by
  apply Subtype.ext
  have hz : ‖(z : ℂ)‖ = 1 := z.norm_coe
  simp [clampDisk, boundaryInclusion, hz]

/-- A closed disk map fixing the actual boundary hits each interior point. -/
private theorem ball_subset_range_of_boundary_fixed (F : C(Disk, ℂ))
    (hF : ∀ z : Circle, F (boundaryInclusion z) = z.val) : ball (0 : ℂ) 1 ⊆ range F := by
  intro w hw
  by_contra hmiss
  let g : ℂ → ℂ := fun z => F (clampDisk z) - w
  have hg : Continuous g := (F.continuous.comp continuous_clampDisk).sub continuous_const
  have hzero : (0 : ℂ) ∉ g '' (univ : Set ℂ) := by
    rintro ⟨z, _, hz⟩
    exact hmiss ⟨clampDisk z, sub_eq_zero.mp hz⟩
  have : ContractibleSpace (univ : Set ℂ) := convex_univ.contractibleSpace univ_nonempty
  have hsc : IsSimplyConnected (univ : Set ℂ) := inferInstanceAs (SimplyConnectedSpace (univ : Set ℂ))
  obtain ⟨L, hL, hExp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hg.continuousOn hzero
  have hLc : Continuous L := continuousOn_univ.mp hL
  have hwn : ‖w‖ < 1 := by simpa only [mem_ball, dist_zero_right] using hw
  let H : C(I × Circle, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨(p.2 : ℂ) - (1 - (p.1 : ℝ)) • w, by
      intro he
      have hp : 0 ≤ 1 - (p.1 : ℝ) := sub_nonneg.mpr p.1.property.2
      have hl : 1 - (p.1 : ℝ) ≤ 1 := sub_le_self _ p.1.property.1
      have hz : ‖(p.2 : ℂ)‖ = 1 := p.2.norm_coe
      rw [sub_eq_zero.mp he, norm_smul, Real.norm_eq_abs, abs_of_nonneg hp] at hz
      have hs : (1 - (p.1 : ℝ)) * ‖w‖ ≤ ‖w‖ := by
        simpa using mul_le_mul_of_nonneg_right hl (norm_nonneg w)
      linarith⟩, by fun_prop⟩
  let initial : C(Circle, ℂ) := ⟨fun z => L z.val, hLc.comp continuous_subtype_val⟩
  have hinit : ∀ z, H (0, z) = (⟨(initial z).exp, (initial z).exp_ne_zero⟩ : {z : ℂ // z ≠ 0}) := by
    intro z
    apply Subtype.ext
    have hh : (L z.val).exp = F (clampDisk z.val) - w := hExp (mem_univ _)
    rw [clampDisk_circle, hF] at hh
    change z.val - (1 - ((0 : I) : ℝ)) • w = (L z.val).exp
    simpa using hh.symm
  let lift := Complex.isCoveringMap_exp.liftHomotopy H initial hinit
  let terminal : C(Circle, ℂ) := lift.comp ((ContinuousMap.const Circle (1 : I)).prodMk (.id Circle))
  apply no_circle_log terminal
  intro z
  have hh := congrArg Subtype.val (congrFun
    (Complex.isCoveringMap_exp.liftHomotopy_lifts H initial hinit) (1, z))
  change (terminal z).exp = z.val - (1 - ((1 : I) : ℝ)) • w at hh
  simpa using hh

private theorem center_mem_ball_of_boundary_fixed (F : C(Disk, ℂ)) (hInj : Function.Injective F)
    (hF : ∀ z : Circle, F (boundaryInclusion z) = z.val) :
    F ⟨0, by simp⟩ ∈ ball (0 : ℂ) 1 := by
  let j : ball (0 : ℂ) 1 → Disk := fun x => ⟨x.val, ball_subset_closedBall x.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have no_boundary (z : ball (0 : ℂ) 1) : ‖F (j z)‖ ≠ 1 := by
    intro he
    let a : Circle := ⟨F (j z), mem_sphere_zero_iff_norm.mpr he⟩
    have hEq : j z = boundaryInclusion a := hInj (hF a).symm
    have hz : ‖(z : ℂ)‖ < 1 := by simpa only [mem_ball, dist_zero_right] using z.property
    have := congrArg (fun x : Disk => ‖x.val‖) hEq
    change ‖(z : ℂ)‖ = ‖F (j z)‖ at this
    linarith
  obtain ⟨p, hp⟩ := ball_subset_range_of_boundary_fixed F hF
    (show (0 : ℂ) ∈ ball (0 : ℂ) 1 by simp)
  have hpbal : p.val ∈ ball (0 : ℂ) 1 := by
    have hle : ‖(p : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using p.property
    rw [mem_ball, dist_zero_right]
    apply lt_of_le_of_ne hle
    intro he
    let a : Circle := ⟨p.val, mem_sphere_zero_iff_norm.mpr he⟩
    have peq : boundaryInclusion a = p := Subtype.ext rfl
    have ha := hF a
    rw [peq, hp] at ha
    have hnorm := congrArg (fun z : ℂ => ‖z‖) ha
    change ‖(0 : ℂ)‖ = ‖(p : ℂ)‖ at hnorm
    simp [he] at hnorm
  let t : ball (0 : ℂ) 1 := ⟨0, by simp⟩
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.mp (convex_ball (0 : ℂ) 1).isPreconnected
  have hconn : IsPreconnected (range fun x => ‖F (j x)‖) :=
    isPreconnected_range (continuous_norm.comp (F.continuous.comp hj))
  have hzero : (0 : ℝ) ∈ range fun x => ‖F (j x)‖ :=
    ⟨⟨p.val, hpbal⟩, by change ‖F p‖ = 0; simp [hp]⟩
  have hlt : ‖F (j t)‖ < 1 := by
    by_contra hn
    have hm : (1 : ℝ) ∈ range fun x => ‖F (j x)‖ :=
      hconn.ordConnected.out hzero (mem_range_self t) ⟨zero_le_one, le_of_not_gt hn⟩
    obtain ⟨x, hx⟩ := hm
    exact no_boundary x hx
  simpa [mem_ball, dist_zero_right, j, t] using hlt

private theorem complex_invariance_of_domain (U : Set ℂ) (hU : IsOpen U)
    (f : U → ℂ) (hf : Continuous f) (hi : Function.Injective f) : IsOpen (range f) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, rfl⟩
  obtain ⟨ε, hε, hUε⟩ := Metric.isOpen_iff.mp hU x.val x.property
  let r := ε / 2
  have hr : 0 < r := half_pos hε
  let domain : Disk → U := fun y => ⟨x.val + r • y.val, hUε (by
    have hy : ‖(y : ℂ)‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using y.property
    have hh : r * ‖(y : ℂ)‖ ≤ r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hy hr.le
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr]
    exact hh.trans_lt (half_lt_self hε))⟩
  have hdomain : Continuous domain := by unfold domain; fun_prop
  have hinj : Function.Injective domain := by
    intro y z he
    apply Subtype.ext
    exact smul_right_injective ℂ hr.ne' (add_left_cancel (congrArg Subtype.val he))
  let B : C(Circle, ℂ) := ⟨f ∘ domain ∘ boundaryInclusion,
    hf.comp (hdomain.comp continuous_boundaryInclusion)⟩
  have hbi : Function.Injective boundaryInclusion := by
    intro a b he
    exact Subtype.ext (congrArg (fun z : Disk => z.val) he)
  obtain ⟨e, he⟩ := WP.Topology.PlanarJordan.extend_circle B (hi.comp (hinj.comp hbi))
  let F : C(Disk, ℂ) := ⟨e.symm ∘ f ∘ domain, e.symm.continuous.comp (hf.comp hdomain)⟩
  have hfixed (z : Circle) : F (boundaryInclusion z) = z.val := by
    let w : sphere (0 : ℂ) 1 := z
    change e.symm (B w) = w.val
    exact (congrArg e.symm (he w).symm).trans (e.symm_apply_apply w.val)
  have hcenter := center_mem_ball_of_boundary_fixed F (e.symm.injective.comp (hi.comp hinj)) hfixed
  have hm : f x ∈ e '' ball (0 : ℂ) 1 := by
    refine ⟨F ⟨0, by simp⟩, hcenter, ?_⟩
    change e (e.symm (f (domain ⟨0, by simp⟩))) = f x
    rw [e.apply_symm_apply]
    congr 1
    apply Subtype.ext
    simp [domain]
  apply Filter.mem_of_superset ((e.isOpenMap _ isOpen_ball).mem_nhds hm)
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨z, hz⟩ := ball_subset_range_of_boundary_fixed F hfixed hw
  exact ⟨domain z, by simpa [F] using congrArg e hz⟩

/-- Invariance of domain for all open subsets of the real plane. -/
theorem planar_invariance_of_domain :
    ∀ (U : Set (ℝ × ℝ)), IsOpen U →
      ∀ (f : U → ℝ × ℝ), Continuous f → Function.Injective f →
        IsOpen (Set.range f) := by
  intro U hU f hf hi
  let E := Complex.equivRealProdCLM.toHomeomorph
  let V := E ⁻¹' U
  let j : V → U := fun z => ⟨E z.val, z.property⟩
  let g : V → ℂ := E.symm ∘ f ∘ j
  have hj : Continuous j := (E.continuous.comp continuous_subtype_val).subtype_mk _
  have hji : Function.Injective j := fun a b h => Subtype.ext (E.injective (congrArg Subtype.val h))
  have hg := complex_invariance_of_domain V (hU.preimage E.continuous) g
    (E.symm.continuous.comp (hf.comp hj)) (E.symm.injective.comp (hi.comp hji))
  have heq : range f = E '' range g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      let z : V := ⟨E.symm x.val, by change E (E.symm x.val) ∈ U; simp [x.property]⟩
      have hz : j z = x := Subtype.ext (E.apply_symm_apply x.val)
      exact ⟨g z, ⟨z, rfl⟩, by change E (E.symm (f (j z))) = f x; simp [hz]⟩
    · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
      exact ⟨j z, by change f (j z) = E (E.symm (f (j z))); simp⟩
  rw [heq]
  exact E.isOpenMap _ hg

end WP.Topology.Classical.PlanarInvarianceOfDomain
