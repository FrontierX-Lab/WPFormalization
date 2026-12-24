import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopSheets

/-! The sum over all actual self-node comparisons gives the retained Hermitian metric. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

open ComplexEtale ComplexEtale.Pieces
open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "pt" => Spec (CommRingCat.of ℂ)
variable {g n d : ℕ} {ι : Type}
    {Y : ι → Family g (n + 2)}
    {P : Pieces Y d} (u : Cutoff P)
    {i j : Index Y} {x y : Model d}

open WP.Geometry.Cohomology
open scoped ContDiff

def branchTrace (i : Index Y) (x : Model d) (t : Fin n) : ℝ :=
  ∑ᶠ z : Sheets u i x, u.weight z.1.val *
    Complex.normSq (Separating.scalar z.2.val t (joinedFrame P i x t)
      (joinedFrame P u.target z.1.val t))

theorem branch_trace (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) (t : Fin n) :
    branchTrace u i x t = metricTrace R u i t.succ.succ x := by
  rw [branchTrace,trace_sheets R u _ hx]
  symm
  apply finsum_eq_of_bijective (sheets u i x) (Equiv.bijective _)
  intro a
  change u.weight a.1.val * Complex.normSq (scalarOf (P := P) a.2 t.succ.succ) =
    u.weight a.1.val * Complex.normSq (Separating.scalar
      (Pinch.act (glued P i x) (glued P u.target a.1.val) a.2) t (joinedFrame P i x t)
      (joinedFrame P u.target a.1.val t))
  rw [scalar_eq]

variable {J : Type} (U : Cutoffs P J) (R : P.Pairs) (t : Fin n)

def norm (i : Index Y) (x : Model d) : ℝ := ∑ᶠ a, branchTrace (U.piece a) i x t

theorem norm_eq (hx : x ∈ (P i).coordinates.domain) :
    norm U t i x = U.normSq R t.succ.succ i x := by
  unfold norm Cutoffs.normSq
  exact finsum_congr fun a => branch_trace (U.piece a) R hx t

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def metric : Hermitian.Metric (line R t.succ.succ) where
  normSq := norm U t
  positive _ _ hx := (norm_eq U R t hx).symm ▸ U.positive R t.succ.succ hx
  smooth _ := (U.smooth R t.succ.succ _).congr (fun _ hx => norm_eq U R t hx)
  compatible a z hz := by
    rw [norm_eq U R t ((diagram R).overlapSub a hz),
      norm_eq U R t ((diagram R).mapsTo a hz)]
    exact (U.metric R t.succ.succ).compatible a z hz

def connection :
    OpenComplexLineConnection (realDiagram R)
      ((realMarked R).line t.succ.succ (realFrames R t.succ.succ)) :=
  chern R t.succ.succ (metric U R t)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
