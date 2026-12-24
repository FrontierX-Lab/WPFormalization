import Papers.WP.Proof.AlgebraicGeometry.ActualComplexSupportedTrace

/-! A compactly supported frame on a target chart gives a smooth
nonnegative squared norm in every source chart, via all comparison sheets. -/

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

structure Cutoff (P : Pieces Y d) where
  target : Index Y
  support : Set (Model d)
  compact : IsCompact support
  inside : support ⊆ (P target).coordinates.domain
  weight : Model d → ℝ
  smooth : ContDiff ℝ ∞ weight
  nonneg : ∀ z, 0 ≤ weight z
  supported : ∀ z, weight z ≠ 0 → z ∈ support

variable (R)

def coeff (i j : Index Y) (k : Fin n) : Γ((R i j).W, ⊤)ˣ :=
  markedCotangentTransition (R i j).span.onCartesianFamilies k ((P i).frames k) ((P j).frames k)

def factor (i j : Index Y) (k : Fin n) (w : Point (R i j).W) : ℂ :=
  complexPointEval w (coeff R i j k).val

theorem factor_nonzero (i j : Index Y) (k : Fin n) (w : Point (R i j).W) :
    factor R i j k w ≠ 0 :=
  ((coeff R i j k).isUnit.map (complexPointEval w)).ne_zero

theorem factor_branch (hx : x ∈ (P i).coordinates.domain)
    (hK : K ⊆ (P j).coordinates.domain) (a : Fibre R i j x K) (k : Fin n) :
    AnalyticAt ℂ (fun z => factor R i j k (branch hx hK a z).2) x :=
  (show RegularNear _ x from (germ hx hK a).lift.analytic).self_of_nhds (coeff R i j k).val

def contribution (u : Cutoff P) (i : Index Y) (k : Fin n) (v : Values R i u.target) : ℝ :=
  u.weight v.1 * Complex.normSq (factor R i u.target k v.2)

def metricTrace (u : Cutoff P) (i : Index Y) (k : Fin n) :=
  trace R i u.target u.support (contribution R u i k)

theorem metricTrace_smooth (u : Cutoff P) (i : Index Y) (k : Fin n) :
    ContDiffOn ℝ ∞ (metricTrace R u i k) (P i).coordinates.domain := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  apply trace_smooth hy u.compact u.inside
  · intro a ha
    exact u.supported _ (left_ne_zero_of_mul ha)
  intro a
  have h : ContDiffAt ℝ ∞ (fun z => factor R i u.target k (branch hy u.inside a z).2) y :=
    ((factor_branch R hy u.inside a k).restrictScalars (𝕜 := ℝ)).contDiffAt
  have h₁ := Complex.reCLM.contDiff.contDiffAt.comp y h
  have h₂ := Complex.imCLM.contDiff.contDiffAt.comp y h
  have hg : ContDiffAt ℝ ∞ (fun z => (branch hy u.inside a z).1) y :=
    ((germ hy u.inside a).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt
  exact (u.smooth.contDiffAt.comp y hg).mul ((h₁.mul h₁).add (h₂.mul h₂))

theorem metricTrace_nonneg (u : Cutoff P) (i : Index Y) (k : Fin n)
    (hx : x ∈ (P i).coordinates.domain) : 0 ≤ metricTrace R u i k x := by
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target x u.support)
  rw [metricTrace, trace, finsum_eq_sum_of_fintype]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (u.nonneg _) (Complex.normSq_nonneg _)

theorem metricTrace_pos (u : Cutoff P) (i : Index Y) (k : Fin n)
    (hx : x ∈ (P i).coordinates.domain) (a : Fibre R i u.target x u.support)
    (ha : 0 < u.weight a.val.1) : 0 < metricTrace R u i k x := by
  let _ := fibre_finite R hx u.compact u.inside
  let _ := Fintype.ofFinite (Fibre R i u.target x u.support)
  rw [metricTrace, trace, finsum_eq_sum_of_fintype]
  exact Finset.sum_pos' (fun _ _ => mul_nonneg (u.nonneg _) (Complex.normSq_nonneg _))
    ⟨a, Finset.mem_univ _, mul_pos ha (Complex.normSq_pos.mpr (factor_nonzero R i _ k _))⟩

end Pieces

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
