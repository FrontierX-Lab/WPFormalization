import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneSheet

/-! Smooth positive local contributions for the second determinant difference. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

local notation "ground" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
variable {Y : ι → Family g n}

namespace Pieces

variable {P : Pieces Y d}

variable {R : P.Pairs} {i j : Index Y} {x : Model d} {K : Set (Model d)}

variable (R)

theorem detFactor_branch (hx : x ∈ (P i).coordinates.domain)
    (hK : K ⊆ (P j).coordinates.domain) (a : Fibre R i j x K) (k : DetFrames P) :
    AnalyticAt ℂ (fun z => detFactor R k i j (branch hx hK a z).2) x :=
  (show RegularNear _ x from (germ hx hK a).lift.analytic).self_of_nhds (detCoeff R k i j).val

def detContribution (u : Cutoff P) (i : Index Y) (k : DetFrames P) (v : Values R i u.target) : ℝ :=
  u.weight v.1 * Complex.normSq (detFactor R k i u.target v.2)

def detMetricTrace (u : Cutoff P) (i : Index Y) (k : DetFrames P) :=
  trace R i u.target u.support (detContribution R u i k)

theorem detMetricTrace_smooth (u : Cutoff P) (i : Index Y) (k : DetFrames P) :
    ContDiffOn ℝ ∞ (detMetricTrace R u i k) (P i).coordinates.domain := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply trace_smooth hy u.compact u.inside
  · intro a ha
    exact u.supported _ (left_ne_zero_of_mul ha)
  intro a
  have h : ContDiffAt ℝ ∞ (fun z => detFactor R k i u.target (branch hy u.inside a z).2) y :=
    ((detFactor_branch R hy u.inside a k).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₁ := Complex.reCLM.contDiff.contDiffAt.comp y h
  have h₂ := Complex.imCLM.contDiff.contDiffAt.comp y h
  have hg : ContDiffAt ℝ ∞ (fun z => (branch hy u.inside a z).1) y :=
    ((germ hy u.inside a).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  exact (u.smooth.contDiffAt.comp y hg).mul ((h₁.mul h₁).add (h₂.mul h₂))

theorem detMetricTrace_nonneg (u : Cutoff P) (i : Index Y) (k : DetFrames P)
    (hx : x ∈ (P i).coordinates.domain) : 0 ≤ detMetricTrace R u i k x := by
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target x u.support)
  rw [detMetricTrace, trace, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (u.nonneg _) (Complex.normSq_nonneg _)

theorem detMetricTrace_pos (u : Cutoff P) (i : Index Y) (k : DetFrames P)
    (hx : x ∈ (P i).coordinates.domain) (a : Fibre R i u.target x u.support)
    (ha : 0 < u.weight a.val.1) : 0 < detMetricTrace R u i k x := by
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target x u.support)
  rw [detMetricTrace, trace, finsum_eq_sum_of_fintype]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (u.nonneg _) (Complex.normSq_nonneg _))
    ⟨a, Finset.mem_univ _, mul_pos ha (Complex.normSq_pos.mpr (detFactor_nonzero R k i _ _))⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
