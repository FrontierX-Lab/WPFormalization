import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedRectangle

/-! A single short-pair event integrates the physical volume at arbitrary ambient lengths. -/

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

def pairMass (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j) (R : ℝ) :=
  ((source hg (rest L i 0) (rest_nonneg hL i 0)).ν
    (event hg (rest L i 0) (rest_nonneg hL i 0) R)).toReal

theorem pair_interval (hg : 3 ≤ g) (i : Fin n) (L : Fin n → ℝ) (hL : ∀ j, 0 ≤ L j)
    {R : ℝ} (hR : 0 < R) (hl : R ≤ 1 / 2) (hb : R ≤ ShortExit.bound) :
    pairMass hg i L hL R = intervalMass g i L R := by
  have hv := actual_rectangle hg (Nat.zero_lt_of_lt i.isLt) [(i,R)]
    (by intro z hz; obtain rfl := List.mem_singleton.mp hz; exact ⟨hR,hl,hb⟩) L hL
  have ht := rest_nonneg hL i 0
  let T := rest L i 0
  have he (y : (source hg T ht).Q) :
      ENNReal.ofReal (labelMass g n (Function.update L i (observed hg T ht y)) /
        child g T (observed hg T ht y)) = 1 := by
    have hx : 0 ≤ observed hg T ht y := Real.sqrt_nonneg _
    have hm := terminal hg i hL hx
    rw [hm,div_self (lt_of_lt_of_eq (child_mass hg _ ht hx).1 hm).ne',
      ENNReal.ofReal_one]
  rw [eventTree] at hv
  refine Eq.trans ?_ hv
  unfold pairMass
  apply congrArg ENNReal.toReal
  calc
    _ = ∫⁻ _y in event hg T ht R, (1 : ℝ≥0∞) ∂(source hg T ht).ν := by
      rw [lintegral_const,Measure.restrict_apply_univ,one_mul]
    _ = _ := lintegral_congr (fun y => (he y).symm)

theorem small_radii : ∀ᶠ R in 𝓝[>] (0 : ℝ),
    0 < R ∧ R ≤ 1 / 2 ∧ R ≤ ShortExit.bound := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ShortExit.bound_pos)] with R h hl hb
  exact ⟨h,le_of_lt hl,le_of_lt hb⟩

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
