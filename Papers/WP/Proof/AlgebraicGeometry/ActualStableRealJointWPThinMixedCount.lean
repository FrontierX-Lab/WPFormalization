import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedRead

/-! Count weighted short-pair events on the actual mixed quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.GenuineChildCut
open ComplexEtale ComplexEtale.Forget Physical.Surgery Set
open scoped ENNReal

namespace Mixed

variable {g n : ℕ} (hr : 2 < 2 * g + n) {L : Fin (n + 1) → ℝ} (hLen : ∀ i, 0 ≤ L i)
local notation "S₁" => Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) L hLen
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) L hLen).Words}
    {t : Fin n}

theorem radius (h₀ : L 0 = 0) (h₁ : L t.succ = 0) (h : Ends (S₁) 0 t.succ w)
    {R : ℝ} (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound) (x : (S₁).X)
    (v : MulAction.orbit (S₁).G w)
    (hv : (readWords x v.val).2 ∈ Ioo 0 R) :
    Real.sqrt (2 * pairMoment 0 t.succ ((S₁).proj x)) = (readWords x v.val).2 := by
  apply Sweep.threshold hv (pairMoment_bounds _ _ _).1
  intro r hr'
  refine (quotient_small hr hLen h hr'.1 (hr'.2.le.trans hl) x).trans ?_
  constructor
  · rintro ⟨u,hu⟩
    have he := single h₀ h₁ h hb x (Ioo_subset_Ioo_right hr'.2.le hu) hv
    subst u
    exact hu.2
  intro h'
  exact ⟨v,hv.1,h'⟩

theorem weighted (h₀ : L 0 = 0) (h₁ : L t.succ = 0) (h : Ends (S₁) 0 t.succ w)
    {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound)
    (u : ℝ → ℝ≥0∞) (x : (S₁).X) :
    wordSeries w (fun z => (Ioo 0 R).indicator u z.2) x =
      {q | pairMoment 0 t.succ q < R ^ 2 / 2}.indicator
        (fun q => u (Real.sqrt (2 * pairMoment 0 t.succ q))) ((S₁).proj x) := by
  rw [sum_orbit]
  by_cases he : (S₁).proj x ∈ {q | pairMoment 0 t.succ q < R ^ 2 / 2}
  · obtain ⟨v,hv⟩ := (quotient_small hr hLen h hR hl x).mp he
    rw [tsum_eq_single v]
    · rw [indicator_of_mem he,indicator_of_mem hv,radius hr hLen h₀ h₁ h hl hb x v hv]
    intro z hz
    exact indicator_of_notMem (fun h' => hz (single h₀ h₁ h hb x h' hv)) _
  rw [indicator_of_notMem he]
  apply ENNReal.tsum_eq_zero.mpr
  intro z
  exact indicator_of_notMem (fun h' => he ((quotient_small hr hLen h hR hl x).mpr ⟨z,h'⟩)) _

end Mixed

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
