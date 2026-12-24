import Papers.WP.Proof.Coefficients.V5CompactParentSignedShifts.Uniform
import Papers.WP.Proof.Analysis.DarbouxCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Topology
namespace WP.V5.Stage1.CompactParent
open Set Filter WP.RandomGeometry

/-- Literal one-mark parent root coefficient, INCLUDING a0=0 forward shift,
in the compact-interior source regime with only eventual saddle membership. -/
theorem actual_compact_one_mark_root (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b) (a0 : ℕ) :
    Tendsto (fun j => realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-a0)/
      (primitiveSaddleX (gs j) (ns j)^((a0 : ℤ)-1)*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)))
      atTop (𝓝 (1 : ℝ)) := by
  apply (actual_parent_compact_signed_varying P gs ns hg hn a b ha hb hx ((a0 : ℤ)-1)).congr'
  filter_upwards [hn.eventually_ge_atTop (a0+1)] with j hj
  have hi : (((ns j-1 : ℕ) : ℤ)-((a0 : ℤ)-1)).toNat=ns j-a0 := by omega
  rw [hi]

/-- Literal two-mark root with the exact factor n*x^(a0-2), INCLUDING
both forward cases a0=0 and a0=1. No factorial/marking factor is absorbed. -/
theorem actual_compact_two_mark_root (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b) (a0 : ℕ) :
    Tendsto (fun j => realCoeff (iteratedDeriv 2 (Phi P (gs j))) (ns j-a0)/
      ((ns j : ℝ)*primitiveSaddleX (gs j) (ns j)^((a0 : ℤ)-2)*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)))
      atTop (𝓝 (1 : ℝ)) := by
  have hnr : Tendsto (fun j => (ns j : ℝ)) atTop atTop := tendsto_natCast_atTop_iff.mpr hn
  have hindex : Tendsto (fun j => (((ns j-a0 : ℕ) : ℝ)+1)/(ns j : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    have ht := (hnr.const_div_atTop ((a0 : ℝ)-1)).neg.add_const 1
    simp only [neg_zero,zero_add] at ht
    apply ht.congr'
    filter_upwards [hn.eventually_ge_atTop (a0+1)] with j hj
    rw [Nat.cast_sub (by omega : a0≤ns j)]
    have hne : (ns j : ℝ)≠0 := by exact_mod_cast (by omega : ns j≠0)
    field_simp
    ring
  have ht := hindex.mul (actual_parent_compact_signed_varying P gs ns hg hn a b ha hb hx ((a0 : ℤ)-2))
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [hn.eventually_ge_atTop (a0+1)] with j hj
  have hi : (((ns j-1 : ℕ) : ℤ)-((a0 : ℤ)-2)).toNat=ns j-a0+1 := by omega
  have hderiv : realCoeff (iteratedDeriv 2 (Phi P (gs j))) (ns j-a0)=
      (((ns j-a0 : ℕ) : ℝ)+1)*realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-a0+1) := by
    simpa only [show 2=1+1 from rfl,iteratedDeriv_succ] using
      Analysis.realCoeff_derivative_exact (iteratedDeriv 1 (Phi P (gs j))) (ns j-a0)
  rw [hderiv,hi]
  ring

/-- Both literal source root-marking cases with their exact common parent
saddle, n^(c-1), and SIGNED x^(a0-c) normalizations. All a0 are retained. -/
theorem actual_compact_marked_root (P : PsiTheory) (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop) (hn : Tendsto ns atTop atTop)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical)
    (hx : ∀ᶠ j in atTop, primitiveSaddleX (gs j) (ns j)∈Icc a b)
    (a0 c : ℕ) (hc : c=1 ∨ c=2) :
    Tendsto (fun j => realCoeff (iteratedDeriv c (Phi P (gs j))) (ns j-a0)/
      ((ns j : ℝ)^(c-1)*primitiveSaddleX (gs j) (ns j)^((a0 : ℤ)-(c : ℤ))*
        realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1))) atTop (𝓝 (1 : ℝ)) := by
  rcases hc with rfl|rfl
  · simpa using actual_compact_one_mark_root P gs ns hg hn a b ha hb hx a0
  · simpa using actual_compact_two_mark_root P gs ns hg hn a b ha hb hx a0

/-- The literal one/two-mark root coefficient equivalent is UNIFORM on the
whole compact saddle interval, with one threshold before all g,n. The
inherited count a0 and marking c are fixed before this threshold. -/
theorem actual_compact_marked_root_uniform (P : PsiTheory) (a0 c : ℕ) (hc : c=1 ∨ c=2)
    (a b : ℝ) (ha : 0<a) (hb : b<xCritical) (η : ℝ) (hη : 0<η) :
    ∃ M : ℕ, ∀ g n : ℕ, M≤g → M≤n → primitiveSaddleX g n∈Icc a b →
      |realCoeff (iteratedDeriv c (Phi P g)) (n-a0)/
        ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - 1| ≤ η := by
  by_contra hbad
  push Not at hbad
  have hchoose (j : ℕ) : ∃ g n : ℕ, j+2≤g ∧ j+2≤n ∧ primitiveSaddleX g n∈Icc a b ∧
      η < |realCoeff (iteratedDeriv c (Phi P g)) (n-a0)/
        ((n : ℝ)^(c-1)*primitiveSaddleX g n^((a0 : ℤ)-(c : ℤ))*
          realCoeff (iteratedDeriv 1 (Phi P g)) (n-1)) - 1| := hbad (j+2)
  choose gs ns hgs hns hxs herr using hchoose
  have hg : Tendsto gs atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with j hj
    have := hgs j
    omega
  have hn : Tendsto ns atTop atTop := by
    apply tendsto_atTop.2
    intro d
    filter_upwards [eventually_ge_atTop d] with j hj
    have := hns j
    omega
  have ht := actual_compact_marked_root P gs ns hg hn a b ha hb (Eventually.of_forall hxs) a0 c hc
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp ht η hη).exists
  have hclose : |realCoeff (iteratedDeriv c (Phi P (gs j))) (ns j-a0)/
      ((ns j : ℝ)^(c-1)*primitiveSaddleX (gs j) (ns j)^((a0 : ℤ)-(c : ℤ))*
        realCoeff (iteratedDeriv 1 (Phi P (gs j))) (ns j-1)) - 1| < η := by
    simpa only [Real.dist_eq] using hj
  exact (not_lt_of_ge hclose.le) (herr j)

end WP.V5.Stage1.CompactParent
