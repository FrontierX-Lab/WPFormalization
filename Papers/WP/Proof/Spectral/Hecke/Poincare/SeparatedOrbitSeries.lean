import Papers.WP.Proof.Geometry.PoincareBallArea
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Hyperbolic area packing provides summability above exponent one for
any uniformly separated actual orbit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Filter Set Metric MeasureTheory
open scoped ENNReal UpperHalfPlane Topology

namespace WP.V5.Spectral.HeckePoincareProof
open WP.Geometry.HyperbolicArea

private def diskArea (r : ℝ) := 2 * Real.pi * (Real.cosh r-1)

private theorem diskArea_pos {r : ℝ} (hr : 0 < r) : 0 < diskArea r :=
  mul_pos (mul_pos two_pos Real.pi_pos) (sub_pos.mpr (Real.one_lt_cosh.mpr hr.ne'))

private theorem real_volume_ball (x : ℍ) {r : ℝ} (hr : 0 < r) :
    volume.real (ball x r) = diskArea r := by
  rw [measureReal_def,volume_ball x r hr.le]
  exact ENNReal.toReal_ofReal (diskArea_pos hr).le

private theorem diskArea_le_exp {r : ℝ} (hr : 0 ≤ r) :
    diskArea r ≤ 2 * Real.pi * Real.exp r := by
  have h : Real.exp (-r) ≤ Real.exp r := Real.exp_le_exp.mpr (by linarith)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.cosh_eq]
  linarith

private theorem finiteBallCount {ι : Type*} (f : ι → ℍ) {r : ℝ} (hr : 0 < r)
    (hSep : ∀ i j, i ≠ j → r+r ≤ dist (f i) (f j)) (o : ℍ) (u : Finset ι)
    {R : ℝ} (hR : 0 ≤ R) (hDist : ∀ i ∈ u, dist o (f i) < R) :
    (u.card : ℝ) ≤ ((2*Real.pi * Real.exp r) / diskArea r) * Real.exp R := by
  have hD : (↑u : Set ι).PairwiseDisjoint (fun i => ball (f i) r) := by
    intro i hi j hj h
    exact ball_disjoint_ball (hSep i j h)
  have hM (i : ι) (_ : i ∈ u) : MeasurableSet (ball (f i) r) := measurableSet_ball
  have hSmall : (⋃ i ∈ u, ball (f i) r) ⊆ ball o (R+r) := by
    intro z hz
    obtain ⟨i,hzi⟩ := mem_iUnion.mp hz
    obtain ⟨hi,hzi⟩ := mem_iUnion.mp hzi
    have hD' : dist z (f i) < r := hzi
    change dist z o < R+r
    linarith [dist_triangle z (f i) o,dist_comm (f i) o,hDist i hi]
  have hVol : volume.real (⋃ i ∈ u, ball (f i) r) ≤ volume.real (ball o (R+r)) :=
    measureReal_mono hSmall (by rw [volume_ball o _ (by linarith)]; simp)
  rw [measureReal_biUnion_finset hD hM (fun i _ => by rw [volume_ball (f i) _ hr.le]; simp),
    real_volume_ball o (show 0 < R+r by linarith)] at hVol
  simp only [real_volume_ball _ hr,Finset.sum_const,nsmul_eq_mul] at hVol
  have hCard : (u.card : ℝ) * diskArea r ≤ 2 * Real.pi * Real.exp (R+r) :=
    hVol.trans (diskArea_le_exp (by linarith))
  have hArea := diskArea_pos hr
  have hi := (le_div_iff₀ hArea).mpr hCard
  convert hi using 1
  rw [Real.exp_add]
  ring

theorem separated_orbit_exp_summable {ι : Type*} (f : ι → ℍ) {r : ℝ} (hr : 0 < r)
    (hSep : ∀ i j, i ≠ j → r+r ≤ dist (f i) (f j)) (o : ℍ) {s : ℝ} (hs : 1 < s) :
    Summable (fun i => Real.exp (-s * dist o (f i))) := by
  let C := (2*Real.pi * Real.exp r) / diskArea r * Real.exp 1
  have hC : 0 ≤ C := by dsimp [C]; positivity [diskArea_pos hr]
  let shell (n : ℕ) : Set ι := {i | ⌊dist o (f i)⌋₊ = n}
  have hUnique (i : ι) : ∃! n, i ∈ shell n :=
    ⟨⌊dist o (f i)⌋₊,rfl,fun n hn => hn.symm⟩
  let g (i : ι) := Real.exp (-s * dist o (f i))
  have hg (i : ι) : 0 ≤ g i := (Real.exp_pos _).le
  have hBound (n : ℕ) (u : Finset (shell n)) :
      ∑ i ∈ u, g i.val ≤ C * Real.exp ((1-s)*(n:ℝ)) := by
    have hBelow (i : shell n) : (n:ℝ) ≤ dist o (f i.val) := by
      have h := Nat.floor_le (a := dist o (f i.val)) dist_nonneg
      have he : ⌊dist o (f i.val)⌋₊ = n := i.property
      rwa [he] at h
    have hAbove (i : shell n) : dist o (f i.val) < (n:ℝ)+1 := by
      have h := Nat.lt_floor_add_one (dist o (f i.val))
      have he : ⌊dist o (f i.val)⌋₊ = n := i.property
      rwa [he] at h
    have hCard := finiteBallCount (fun i : shell n => f i.val) hr
      (fun i j h => hSep i.val j.val (fun h' => h (Subtype.ext h'))) o u
      (show 0 ≤ (n:ℝ)+1 by positivity) (fun i _ => hAbove i)
    calc
      _ ≤ ∑ i ∈ u, Real.exp (-s*(n:ℝ)) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hBelow i) (by linarith))
      _ = (u.card:ℝ) * Real.exp (-s*(n:ℝ)) := by simp
      _ ≤ ((2*Real.pi * Real.exp r) / diskArea r) *
          Real.exp ((n:ℝ)+1) * Real.exp (-s*(n:ℝ)) :=
        mul_le_mul_of_nonneg_right hCard (Real.exp_pos _).le
      _ = _ := by
        rw [Real.exp_add,show (1-s)*(n:ℝ) = (n:ℝ) + -s*(n:ℝ) by ring,Real.exp_add]
        simp only [C]
        ring
  suffices Summable g by exact this
  refine (summable_partition hg hUnique).2 ⟨fun n => summable_of_sum_le (fun i => hg i.val) (hBound n),?_⟩
  have hUpper : Summable (fun n : ℕ => C * Real.exp ((1-s)*(n:ℝ))) := by
    have hGeo : Summable (fun n : ℕ => (Real.exp (1-s))^n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    simpa only [mul_comm (1-s),Real.exp_nat_mul] using hGeo.mul_left C
  exact hUpper.of_nonneg_of_le (fun n => tsum_nonneg (fun i : shell n => hg i.val))
    (fun n => tsum_le_of_sum_le' (by positivity) (hBound n))

#print axioms separated_orbit_exp_summable

end WP.V5.Spectral.HeckePoincareProof
