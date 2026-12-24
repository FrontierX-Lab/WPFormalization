import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinTree

/-! Recover the unique physical neck radius directly from every smaller threshold. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External Cutting WP.V5.GenuineChildCut WP.Analysis.DifferentialPolynomials
open Filter MeasureTheory Set
open scoped _root_.Topology

variable {g n : ℕ}
local notation "V" => WP.boundaryVolumeModel topologicalPsiTheory
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open WP.V5.Local WP.V5.Local.FN
open scoped ENNReal

namespace Sweep

open Physical.Surgery WP.V5.Local.BorderedWP
open ComplexEtale ComplexEtale.Forget

variable (hr : 2 < 2 * g + n)
local notation "S₁" => Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)
variable {w : (Leading.Fixed.mk g (n + 1) (Collision.stable_succ hr) 0 (fun _ => le_rfl)).Words}
    {t : Fin n}

theorem threshold {x m R : ℝ} (hx : x ∈ Ioo 0 R) (hm : 0 ≤ m)
    (h : ∀ r ∈ Ioo 0 R, m < r ^ 2 / 2 ↔ x < r) : Real.sqrt (2*m) = x := by
  have he := Real.sq_sqrt (show 0 ≤ 2 * m by linarith)
  have ha := Real.sqrt_nonneg (2*m)
  apply le_antisymm
  · by_contra! hb
    obtain ⟨y,hy,hz⟩ := exists_between (lt_min hb hx.2)
    have ht := (h y ⟨hx.1.trans hy,(lt_min_iff.mp hz).2⟩).mpr hy
    nlinarith [(lt_min_iff.mp hz).1,hx.1]
  have hl := mt (h x hx).mp (lt_irrefl x)
  nlinarith [hx.1]

theorem read_radius (h : Ends (S₁) 0 t.succ w)
    {R : ℝ} (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound) (x : (S₁).X)
    (v : MulAction.orbit (S₁).G w)
    (hv : (readWords (S := S₁) x v.val).2 ∈ Ioo 0 R) :
    Real.sqrt (2 * pairMoment 0 t.succ ((S₁).proj x)) = (readWords (S := S₁) x v.val).2 := by
  obtain ⟨σ,rfl⟩ := Quot.exists_rep x
  apply threshold hv (pairMoment_bounds _ _ _).1
  intro r hr'
  refine (ShortExit.small_iff hr σ h hr'.1 (hr'.2.le.trans hl)).trans ?_
  constructor
  · rintro ⟨u,hu⟩
    have he := ShortExit.single hr σ h hb (Ioo_subset_Ioo_right hr'.2.le hu) hv
    subst u
    exact hu.2
  intro h'
  exact ⟨v,hv.1,h'⟩

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
