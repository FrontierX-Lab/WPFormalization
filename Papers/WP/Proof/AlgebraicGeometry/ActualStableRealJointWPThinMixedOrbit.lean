import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinMixedUnique

/-! Bound weighted sums by the mass of the mixed parent quotient. -/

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

theorem series_le {S : Fixed} {i j : Fin S.n} {w : S.Words}
    (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w)
    {r : ℝ} (hr : r ≤ ShortExit.bound) (f : ℝ → ℝ≥0∞)
    (hf : ∀ x ∈ Ioo 0 r, f x ≤ 1) (X : S.X) :
    wordSeries w (fun z => (Ioo 0 r).indicator f z.2) X ≤ 1 := by
  rw [sum_orbit]
  by_cases he : ∃ v : MulAction.orbit S.G w, (readWords X v.val).2 ∈ Ioo 0 r
  · obtain ⟨v,hv⟩ := he
    rw [tsum_eq_single v]
    · rw [indicator_of_mem hv]
      exact hf _ hv
    intro u hu
    exact indicator_of_notMem (fun h' => hu (Mixed.single hi hj h hr X h' hv)) _
  push Not at he
  simp only [indicator_of_notMem (he _),tsum_zero,zero_le]

theorem orbital_le (hg : 3 ≤ g) (T : List ℝ) (hT : Nonneg T) {r : ℝ}
    (hr : r ≤ ShortExit.bound) (f : ℝ → ℝ≥0∞)
    (hf : ∀ x ∈ Ioo 0 r, f x ≤ 1) :
    orbital hg T hT ((Ioo 0 r).indicator f) ≤ (source hg T hT).ν univ := by
  have h := (exists_code hg T hT).choose_spec
  unfold orbital
  calc
    _ ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂(source hg T hT).ν :=
      lintegral_mono (fun _ => series_le rfl rfl h hr f hf _)
    _ = _ := by rw [lintegral_const,one_mul]

end Sweep

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
