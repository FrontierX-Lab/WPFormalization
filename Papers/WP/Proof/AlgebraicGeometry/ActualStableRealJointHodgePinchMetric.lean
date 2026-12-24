import Papers.WP.Proof.AlgebraicGeometry.ActualClutchLoopMetric
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgePinchBlocks

/-! The Hermitian norms obtained by summing the actual nodal conormal coefficients. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.AlgebraicGeometry.UniversalSmoothing.GRR

namespace WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop

variable {K B : Type} [Field K] [CommRing B] [Algebra K B]
local notation "k" => Spec (CommRingCat.of K)
local notation:max "pt " A:max => Spec (CommRingCat.of A)

open ComplexEtale ComplexEtale.Pieces
open WP.Geometry.IntrinsicConormalMatching.Coherence WP.Geometry.Cohomology
open scoped ContDiff
variable {g n d : ℕ} {ι : Type} {Y : ι → Family g (n + 2)}
    {P : Pieces Y d} (u : Cutoff P)
    {i j : Index Y} {x y : Model d}

def nodeScalar (v : Pinch.Oriented (glued P i x) (glued P j y)) (s : Bool) : ℂ :=
  complexPointEval (𝟙 (pt ℂ))
    (unitIsoCoefficient ((Separating.frame P i x (Pinch.slot n s) ≪≫
      Pinch.branchIso (glued P i x) (glued P j y) v s) ≪≫
      (Separating.frame P j y (Pinch.slot n s)).symm)).val

theorem node_scalar_eq (w : P.curve i x ⟶ P.curve j y) (s : Bool) :
    nodeScalar (P := P) (Pinch.ordered_equiv (glued P i x) (glued P j y) w) s =
      scalarOf (P := P) w (Pinch.slot n s) := by
  rw [nodeScalar,Pinch.branchIso_act,← Separating.scalar_frame]
  rfl

def nodeTrace (i : Index Y) (x : Model d) (s : Bool) : ℝ :=
  ∑ᶠ z : Sheets u i x, u.weight z.1.val *
    Complex.normSq (nodeScalar (P := P) (i := i) (j := u.target) (x := x) (y := z.1.val) z.2 s)

theorem node_trace (R : P.Pairs) (hx : x ∈ (P i).coordinates.domain) (s : Bool) :
    nodeTrace u i x s = metricTrace R u i (Pinch.slot n s) x := by
  rw [nodeTrace,trace_sheets R u _ hx]
  symm
  apply finsum_eq_of_bijective (sheets u i x) (Equiv.bijective _)
  intro a
  exact congrArg (fun c => u.weight a.1.val * Complex.normSq c)
    (node_scalar_eq (P := P) (i := i) (j := u.target) (x := x) (y := a.1.val) a.2 s).symm

variable {J : Type} (U : Cutoffs P J) (R : P.Pairs) (s : Bool)

def nodeNorm (i : Index Y) (x : Model d) : ℝ := ∑ᶠ a, nodeTrace (U.piece a) i x s

theorem node_norm (hx : x ∈ (P i).coordinates.domain) :
    nodeNorm U s i x = U.normSq R (Pinch.slot n s) i x := by
  unfold nodeNorm Cutoffs.normSq
  exact finsum_congr fun a => node_trace (U.piece a) R hx s

variable [∀ i, LocallyOfFiniteType (Y i).ground]

def nodeMetric : Hermitian.Metric (line R (Pinch.slot n s)) where
  normSq := nodeNorm U s
  positive _ _ hx := (node_norm U R s hx).symm ▸ U.positive R (Pinch.slot n s) hx
  smooth _ := (U.smooth R (Pinch.slot n s) _).congr (fun _ hx => node_norm U R s hx)
  compatible a z hz := by
    rw [node_norm U R s ((diagram R).overlapSub a hz),
      node_norm U R s ((diagram R).mapsTo a hz)]
    exact (U.metric R (Pinch.slot n s)).compatible a z hz

def nodeConnection :
    OpenComplexLineConnection (realDiagram R)
      ((realMarked R).line (Pinch.slot n s) (realFrames R (Pinch.slot n s))) :=
  chern R (Pinch.slot n s) (nodeMetric U R s)

end WP.AlgebraicGeometry.MarkedCurves.Clutch.Loop
