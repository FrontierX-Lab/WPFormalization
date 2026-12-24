import Papers.WP.Proof.Geometry.CompactConvexQuotientConnected
import Papers.WP.Proof.Geometry.HyperbolicParabolicDeformation
import Papers.WP.Proof.Geometry.ActualParabolicCuspClasses
import Mathlib.Topology.Order.Compact

set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped UpperHalfPlane MatrixGroups Pointwise Topology
open Set Metric Filter

namespace WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicGaussBonnet
open Axial Axial.AxisClassification Axial.ParabolicDeformation

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Proper bounded movers and compactness give one genuine gap on K, including
when the finite set of nonidentity small movers is empty. -/
lemma compact_uniform_displacement_gap (K : Set ℍ) (hK : IsCompact K) (o : ℍ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ∀ γ : Γ, γ ≠ 1 → ε ≤ dist z (γ • z) := by
  classical
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 o
  let S : Set Γ := {γ | γ ∈ localMovers Γ o (R + 1) ∧ γ ≠ 1}
  have hS : S.Finite := (localMovers Γ o (R + 1)).finite_toSet.subset (fun _ h => h.1)
  have hprod : IsCompact (K ×ˢ S) := hK.prod hS.isCompact
  have hd : Continuous (fun p : ℍ × Γ => dist p.1 (p.2 • p.1)) := by fun_prop
  obtain ⟨a, ha, hmin⟩ := hprod.exists_forall_le' hd.continuousOn (a := 0) (by
    rintro ⟨z, γ⟩ ⟨_, hγ⟩
    exact dist_pos.mpr (fun h => hγ.2 (IsCancelSMul.eq_one_of_smul h.symm)))
  refine ⟨min a 1, lt_min ha (by norm_num), ?_⟩
  intro z hz γ hγ
  by_cases hsmall : dist z (γ • z) ≤ 1
  · have hzR : dist z o ≤ R := hKR hz
    have htri : dist o (γ • o) ≤ 2 * R + 1 := by
      calc
        dist o (γ • o) ≤ dist o z + dist z (γ • z) + dist (γ • z) (γ • o) :=
          dist_triangle4 _ _ _ _
        _ = 2 * dist z o + dist z (γ • z) := by
          rw [(OrbitSurface.isometry_action Γ γ).dist_eq, dist_comm o z]
          ring
        _ ≤ 2 * R + 1 := by linarith
    have hm : γ ∈ S := ⟨(mem_localMovers Γ o (R + 1) γ).mpr (by linarith), hγ⟩
    exact (min_le_left a 1).trans (hmin (z, γ) ⟨hz, hm⟩)
  · exact (min_le_right a 1).trans (lt_of_not_ge hsmall).le

/-- The original quotient and conjugation transport the same positive gap to
all of C, rather than just to the chosen compact fundamental representatives. -/
theorem exists_uniform_domain_displacement_gap (C : Set ℍ) (o : ℍ)
    (hInv : Invariant Γ C) (hQ : IsCompact (imageDomain Γ C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ C, ∀ γ : Γ, γ ≠ 1 → ε ≤ dist z (γ • z) := by
  obtain ⟨ε, hε, hgap⟩ := compact_uniform_displacement_gap Γ
    (fundamentalDomain Γ C o) (fundamentalDomain_compact Γ C o hInv hQ) o
  refine ⟨ε, hε, ?_⟩
  intro z hz γ hγ
  obtain ⟨w, hw⟩ := fundamentalProjection_surjective Γ C o hInv
    ⟨OrbitSurface.projection Γ z, ⟨z, hz, rfl⟩⟩
  have hp : OrbitSurface.projection Γ w.val = OrbitSurface.projection Γ z :=
    congrArg Subtype.val hw
  obtain ⟨β, hβ⟩ := (OrbitSurface.projection_eq_iff Γ w.val z).mp hp
  let η : Γ := β⁻¹ * γ * β
  have hη : η ≠ 1 := by
    intro h
    have hh := congrArg (fun t : Γ => β * t * β⁻¹) h
    have : γ = 1 := by simpa [η, mul_assoc] using hh
    exact hγ this
  have hd : dist w.val (η • w.val) = dist z (γ • z) := by
    rw [← (OrbitSurface.isometry_action Γ β).dist_eq]
    simp only [η, mul_smul, smul_inv_smul, hβ]
  rw [← hd]
  exact hgap w.val w.property η hη

/-- Literal symmetric orbit endpoints and their high semicircle midpoint. -/
def symmetricParabolicPoint (x y : ℝ) (hy : 0 < y) : ℍ := ⟨⟨x, y⟩, hy⟩

def symmetricParabolicMidpoint (x y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨⟨0, Real.sqrt (x ^ 2 + y ^ 2)⟩,
    Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hy))⟩

/-- The midpoint is on the actual inverse-Klein chord, not an arbitrary high point. -/
lemma symmetricParabolicMidpoint_mem (D : Set ℍ) (hconv : GeodesicallyConvex D)
    (x y : ℝ) (hy : 0 < y)
    (hm : symmetricParabolicPoint (-x) y hy ∈ D)
    (hp : symmetricParabolicPoint x y hy ∈ D) :
    symmetricParabolicMidpoint x y hy ∈ D := by
  have he : klein (symmetricParabolicMidpoint x y hy) =
      (1 / 2 : ℝ) • klein (symmetricParabolicPoint (-x) y hy) +
      (1 / 2 : ℝ) • klein (symmetricParabolicPoint x y hy) := by
    have hs : (Real.sqrt (x ^ 2 + y ^ 2)) ^ 2 = x ^ 2 + y ^ 2 :=
      Real.sq_sqrt (by positivity)
    apply Complex.ext <;>
      simp only [klein, kleinDenom, symmetricParabolicPoint, symmetricParabolicMidpoint,
        Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
        UpperHalfPlane.re, UpperHalfPlane.im, hs, neg_sq]
    all_goals ring
  have hh := convex_klein_image D hconv ⟨_, hm, rfl⟩ ⟨_, hp, rfl⟩
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← he] at hh
  obtain ⟨w, hw, hew⟩ := hh
  exact klein_injective hew ▸ hw

lemma unipotent_add_action (s t : ℝ) (z : ℍ) :
    unipotent s • (unipotent t • z) = unipotent (s + t) • z := by
  simp only [unipotent_smul, vadd_vadd]

lemma unipotent_zero_action (z : ℍ) : unipotent 0 • z = z := by
  simp

lemma unipotent_nat_mem (D : Set ℍ) (s : ℝ)
    (hstep : ∀ z ∈ D, unipotent s • z ∈ D) (z : ℍ) (hz : z ∈ D) (n : ℕ) :
    unipotent ((n : ℝ) * s) • z ∈ D := by
  induction n with
  | zero => simpa only [Nat.cast_zero, zero_mul, unipotent_zero_action] using hz
  | succ n ih =>
    have hh := hstep _ ih
    rw [unipotent_add_action] at hh
    convert hh using 1
    push_cast
    congr 1
    ring

/-- Unipotent invariance supplies arbitrarily small displacement points INSIDE
this same convex domain. Both finite orbit endpoints and their midpoint are real points. -/
lemma exists_small_unipotent_displacement_in_domain (D : Set ℍ)
    (hconv : GeodesicallyConvex D) (y : ℝ) (hy : 0 < y)
    (hzero : symmetricParabolicPoint 0 y hy ∈ D) (s : ℝ) (hs : s ≠ 0)
    (hplus : ∀ z ∈ D, unipotent s • z ∈ D)
    (hminus : ∀ z ∈ D, unipotent (-s) • z ∈ D)
    (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ D, dist z (unipotent s • z) < ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
  have hnpos : (0 : ℝ) < n := lt_trans (one_div_pos.mpr hε) hn
  have hns : |(n : ℝ) * s| = (n : ℝ) * |s| := by rw [abs_mul, abs_of_pos hnpos]
  let z := symmetricParabolicMidpoint ((n : ℝ) * s) y hy
  have hm : symmetricParabolicPoint (-((n : ℝ) * s)) y hy ∈ D := by
    have hh := unipotent_nat_mem D (-s) hminus _ hzero n
    convert hh using 1
    apply UpperHalfPlane.ext_re_im <;>
      simp [unipotent_smul, symmetricParabolicPoint, UpperHalfPlane.vadd_re,
        UpperHalfPlane.vadd_im]
  have hp : symmetricParabolicPoint ((n : ℝ) * s) y hy ∈ D := by
    have hh := unipotent_nat_mem D s hplus _ hzero n
    convert hh using 1
    apply UpperHalfPlane.ext_re_im <;>
      simp [unipotent_smul, symmetricParabolicPoint, UpperHalfPlane.vadd_re,
        UpperHalfPlane.vadd_im]
  refine ⟨z, symmetricParabolicMidpoint_mem D hconv _ y hy hm hp, ?_⟩
  apply (unipotent_displacement_le s z).trans_lt
  have hspos : 0 < |s| := abs_pos.mpr hs
  have hheight : (n : ℝ) * |s| ≤ z.im := by
    change (n : ℝ) * |s| ≤ Real.sqrt (((n : ℝ) * s) ^ 2 + y ^ 2)
    rw [← hns, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg y])
  rw [div_lt_iff₀ z.im_pos]
  have hnε : 1 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hh := mul_le_mul_of_nonneg_left hheight hε.le
  nlinarith only [hh, mul_lt_mul_of_pos_right hnε hspos]

/-- Compactness rules out the true parabolic action on C by an actual midpoint
contradiction. No assertion about arbitrary high points lying in C is used. -/
theorem nonidentity_abs_trace_gt_two (C : Set ℍ) (o : ℍ)
    (hInv : Invariant Γ C) (hconv : GeodesicallyConvex C) (ho : o ∈ C)
    (hQ : IsCompact (imageDomain Γ C)) (γ : Γ) (hγ : γ ≠ 1) :
    2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  have hge := FreeLoops.abs_trace_ge_two Γ γ
  apply lt_of_le_of_ne hge
  intro he
  obtain ⟨P, s, hA⟩ := exists_unipotent_action_of_abs_trace_eq_two γ he.symm
  have hs : s ≠ 0 := by
    intro hs
    have hf := hA UpperHalfPlane.I
    rw [hs, unipotent_zero_action] at hf
    exact hγ (IsCancelSMul.eq_one_of_smul hf)
  let p : ℍ := P⁻¹ • o
  let Q : SL(2, ℝ) := P * unipotent p.re
  have hQa (z : ℍ) : (γ : SL(2, ℝ)) • (Q • z) = Q • (unipotent s • z) := by
    dsimp only [Q]
    rw [mul_smul, hA, mul_smul, unipotent_add_action, unipotent_add_action, add_comm s]
  let D := (fun z : ℍ => Q • z) ⁻¹' C
  have hDconv : GeodesicallyConvex D := geodesicallyConvex_smul_preimage C hconv Q
  have hzero : symmetricParabolicPoint 0 p.im p.im_pos ∈ D := by
    have hp : unipotent p.re • symmetricParabolicPoint 0 p.im p.im_pos = p := by
      apply UpperHalfPlane.ext_re_im <;>
        simp [unipotent_smul, symmetricParabolicPoint, UpperHalfPlane.vadd_re,
          UpperHalfPlane.vadd_im]
    change Q • symmetricParabolicPoint 0 p.im p.im_pos ∈ C
    dsimp only [Q]
    rw [mul_smul, hp]
    simpa only [p, smul_inv_smul] using ho
  have hplus : ∀ z ∈ D, unipotent s • z ∈ D := by
    intro z hz
    change Q • (unipotent s • z) ∈ C
    rw [← hQa]
    exact hInv γ (Q • z) hz
  have hminus : ∀ z ∈ D, unipotent (-s) • z ∈ D := by
    intro z hz
    have heq : (γ : SL(2, ℝ)) • (Q • (unipotent (-s) • z)) = Q • z := by
      rw [hQa, unipotent_add_action, add_neg_cancel, unipotent_zero_action]
    have heq' : Q • (unipotent (-s) • z) = γ⁻¹ • (Q • z) := by
      have heqSL : (γ : SL(2, ℝ))⁻¹ • ((γ : SL(2, ℝ)) •
          (Q • (unipotent (-s) • z))) = γ⁻¹ • (Q • z) :=
        congrArg (fun w : ℍ => γ⁻¹ • w) heq
      simpa only [inv_smul_smul] using heqSL
    change Q • (unipotent (-s) • z) ∈ C
    rw [heq']
    exact hInv γ⁻¹ (Q • z) hz
  obtain ⟨ε, hε, hgap⟩ := exists_uniform_domain_displacement_gap Γ C o hInv hQ
  obtain ⟨z, hz, hd⟩ := exists_small_unipotent_displacement_in_domain D hDconv
    p.im p.im_pos hzero s hs hplus hminus ε hε
  have hg := hgap (Q • z) hz γ hγ
  have hdist : dist (Q • z) (γ • (Q • z)) = dist z (unipotent s • z) := by
    change dist (Q • z) ((γ : SL(2, ℝ)) • (Q • z)) = _
    rw [hQa, (isometry_smul ℍ Q).dist_eq]
  rw [hdist] at hg
  exact (not_lt_of_ge hg) hd

/-- The original primitive parabolic subtype, and hence its actual conjugacy
quotient, is empty. No finite-type or desired cusp field is supplied. -/
theorem isEmpty_parabolicCuspClass (C : Set ℍ) (o : ℍ)
    (hInv : Invariant Γ C) (hconv : GeodesicallyConvex C) (ho : o ∈ C)
    (hQ : IsCompact (imageDomain Γ C)) : IsEmpty
      (WP.Geometry.HyperbolicCusps.ParabolicCuspClass Γ) := by
  have : IsEmpty (WP.Geometry.HyperbolicCusps.primitiveParabolics Γ) := ⟨fun p => by
    have hh := nonidentity_abs_trace_gt_two Γ C o hInv hconv ho hQ p.val p.property.1
    exact (ne_of_gt hh) p.property.2.1⟩
  exact ⟨fun c => Quotient.inductionOn c (fun p => isEmptyElim p)⟩

end WP.Geometry.HyperbolicModel.ConvexDomain
