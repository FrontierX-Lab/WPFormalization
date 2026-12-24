import Papers.WP.Proof.V5.ShortCurves.Proofs.Nonstar.VolumeWindow

/-! A genuine budget-grouped nonstar bound, with the complete cusp-label cost.
This is stronger than the public individual-orbit specialization. -/

noncomputable section
universe u v w z
namespace WP.V5.Stage1.ShortNonstar
open Set Filter MeasureTheory RandomGeometry WP.External
open scoped Topology BigOperators

/-- Literal finite sum of all actual labeled nonstar cuts in one cusp/degree budget. -/
def budgetFiberSum
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r : ℕ) (k : Fin r → ℕ) (hg : 1 ≤ g) (a d : ℕ) (I : Fin r → Set ℝ) : ℝ :=
  ∑ o ∈ Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k =>
    generalPlanarOrbitCusps T hg o.val = a ∧ generalPlanarOrbitDegree T hg o.val = d),
    generalPlanarRemainderMomentTerm T o I

lemma nonstar_fiber_prefactor_bound
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    (g n r : ℕ) (k : Fin r → ℕ) (hg : 2 ≤ g) (hn : (∑ i,k i) < n) (hn2 : 2 ≤ n)
    (a d : ℕ) (ha : a ≤ ∑ i,k i) (hbudget : r+d ≤ a)
    (t : ℝ) (ht : 0 < t) (I : Fin r → Set ℝ)
    (hsub : ∀ i, I i ⊆ Icc 0 (t/Real.sqrt (primitivePlanarEffectiveScale g n)))
    (hsmall : t/Real.sqrt (primitivePlanarEffectiveScale g n) ≤ 1)
    (hvol : ((2*Real.pi^2)*(n : ℝ)/primitiveSaddleX g n)^(a-d)*
      volumeModel P g (n-(a-d))/volumeModel P g n ≤ 2) :
    (∑ o ∈ Finset.univ.filter (fun o : GeneralPlanarRemainderOrbit T g n r k =>
      generalPlanarOrbitCusps T (by omega : 1 ≤ g) o.val = a ∧
        generalPlanarOrbitDegree T (by omega : 1 ≤ g) o.val = d),
      generalPlanarRemainderMomentTerm T o I) ≤
      nonstarConstant P r (∑ i,k i) t * densityPower (n : ℝ) (primitiveSaddleX g n) r a d := by
  have hn1 : 1 ≤ n := by omega
  have hx := general_planar_saddle_mem g n (by omega) hn2
  have hq : 0 < primitivePlanarEffectiveScale g n := by
    unfold primitivePlanarEffectiveScale
    exact div_pos (mul_pos (by exact_mod_cast (show 0 < n by omega)) hx.1) (by positivity)
  have hL : 0 ≤ t/Real.sqrt (primitivePlanarEffectiveScale g n) := by positivity
  have hupper := generalPlanarRemainder_fiber_term_upper T hg hn a d ha I _ hL hsub
  rw [ite_eq_left hbudget] at hupper
  have hlen : (t/Real.sqrt (primitivePlanarEffectiveScale g n))^2/2 =
      t^2/(2*(primitivePlanarEffectiveScale g n)) := by
    rw [div_pow, Real.sq_sqrt hq.le]
    ring
  have hshift : n-a+d = n-(a-d) := by omega
  have hV := (diagonal_volume_pos_nonempty P g n hn1 (by unfold Stable; omega)).ne'
  have hbase := nonstar_base_factor_bound (n : ℝ) (primitiveSaddleX g n) (2*Real.pi^2)
    (volumeModel P g n) (volumeModel P g (n-(a-d))) t r a d (∑ i,k i)
    (by exact_mod_cast (show 0 < n by omega)) hx.1 (by positivity) hV hbudget ha hvol
  have hbase' : (n : ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n *
      ((t/Real.sqrt (primitivePlanarEffectiveScale g n))^2/2)^r ≤
        (2*(max 1 (2*Real.pi^2)⁻¹)^(∑ i,k i)*(2*t^2)^r)*
          densityPower (n : ℝ) (primitiveSaddleX g n) r a d := by
    rw [hlen,hshift]
    exact hbase
  have he : Real.exp ((r : ℝ)*(t/Real.sqrt (primitivePlanarEffectiveScale g n))) ≤
      Real.exp (r : ℝ) := Real.exp_le_exp.mpr
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg r))
  have hcap := (generalPlanarZeroVolumeCap_pos P ((∑ i,k i)+2*r)).le
  have hconst : 0 ≤ (((r+1)^(2*r+(∑ i,k i)) : ℕ) : ℝ) *
      (Real.exp (r : ℝ)*(generalPlanarZeroVolumeCap P ((∑ i,k i)+2*r))^r) := by positivity
  have hbase0 : 0 ≤ (n : ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n *
      ((t/Real.sqrt (primitivePlanarEffectiveScale g n))^2/2)^r := by
    have hchild := (diagonal_volume_pos_nonempty P g (n-a+d) (by omega)
      (by unfold Stable; omega)).le
    have hp := (diagonal_volume_pos_nonempty P g n hn1 (by unfold Stable; omega)).le
    positivity
  calc
    _ ≤ _ := hupper
    _ ≤ (((r+1)^(2*r+(∑ i,k i)) : ℕ) : ℝ) *
        (Real.exp (r : ℝ)*(generalPlanarZeroVolumeCap P ((∑ i,k i)+2*r))^r) *
        ((n : ℝ)^a*volumeModel P g (n-a+d)/volumeModel P g n *
          ((t/Real.sqrt (primitivePlanarEffectiveScale g n))^2/2)^r) := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right he (pow_nonneg hcap r)) (by positivity)) hbase0
    _ ≤ (((r+1)^(2*r+(∑ i,k i)) : ℕ) : ℝ) *
        (Real.exp (r : ℝ)*(generalPlanarZeroVolumeCap P ((∑ i,k i)+2*r))^r) *
        ((2*(max 1 (2*Real.pi^2)⁻¹)^(∑ i,k i)*(2*t^2)^r)*
          densityPower (n : ℝ) (primitiveSaddleX g n) r a d) :=
      mul_le_mul_of_nonneg_left hbase' hconst
    _ = _ := by unfold nonstarConstant; ring

end WP.V5.Stage1.ShortNonstar
