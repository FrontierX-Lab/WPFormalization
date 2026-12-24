import Mathlib
import Mathlib.Analysis.InnerProductSpace.LinearPMap

/-! Definitions for actual partially defined complex Hilbert-space operators.
The spectrum is defined by a bounded two-sided resolvent, not by an arbitrary
eigenvalue sequence. Point spectrum includes embedded eigenvalues. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Task2.CriticalMoving.PartialSpectral
open Set MeasureTheory
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exact condition that a linear relation is the graph of an operator. -/
def GraphSingleValued (G : Submodule ℂ (H × H)) : Prop :=
  ∀ p ∈ G, p.1 = 0 → p.2 = 0

/-- Construct an operator from a genuine graph, without a junk zero branch. -/
def operatorFromGraph (G : Submodule ℂ (H × H)) (hG : GraphSingleValued G) :
    H →ₗ.[ℂ] H where
  domain := G.map (LinearMap.fst ℂ H H)
  toFun := G.toLinearPMapAux hG

theorem operatorFromGraph_eq (G : Submodule ℂ (H × H)) (hG : GraphSingleValued G) :
    operatorFromGraph G hG = G.toLinearPMap := by
  refine LinearPMap.ext (f := operatorFromGraph G hG) (g := G.toLinearPMap) rfl ?_
  intro x hx hy
  exact (G.toLinearPMap_apply_aux hG ⟨x, hx⟩).symm

theorem operatorFromGraph_graph (G : Submodule ℂ (H × H)) (hG : GraphSingleValued G) :
    (operatorFromGraph G hG).graph = G := by
  rw [operatorFromGraph_eq, G.toLinearPMap_graph_eq hG]

/-- A bounded two-sided inverse to A-z on the actual operator domain. -/
def IsResolventAt (A : H →ₗ.[ℂ] H) (z : ℂ) : Prop :=
  ∃ R : H →L[ℂ] H,
    (∀ y : H, ∃ hRy : R y ∈ A.domain,
      A ⟨R y, hRy⟩ - z • R y = y) ∧
    (∀ x : A.domain, R (A x - z • (x : H)) = (x : H))

def complexSpectrum (A : H →ₗ.[ℂ] H) : Set ℂ := {z | ¬ IsResolventAt A z}

def realSpectrum (A : H →ₗ.[ℂ] H) : Set ℝ := {lam | (lam : ℂ) ∈ complexSpectrum A}

/-- The full eigenspace in the ambient Hilbert space, retaining domain membership. -/
def eigenspace (A : H →ₗ.[ℂ] H) (lam : ℝ) : Submodule ℂ H :=
  (LinearMap.ker (A.toFun - (lam : ℂ) • A.domain.subtype)).map A.domain.subtype

def IsEigenvalue (A : H →ₗ.[ℂ] H) (lam : ℝ) : Prop := eigenspace A lam ≠ ⊥

/-- Extended dimension, meaningful before finite-dimensionality is proved. -/
def extendedDimension (V : Submodule ℂ H) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ (_h : ∃ v : Fin k → H,
    LinearIndependent ℂ v ∧ ∀ i, v i ∈ V), (k : ℝ≥0∞)

def multiplicity (A : H →ₗ.[ℂ] H) (lam : ℝ) : ℝ≥0∞ :=
  extendedDimension (eigenspace A lam)

/-- Every L2 eigenvalue, including embedded eigenvalues, with its full multiplicity. -/
def pointSpectralMeasure (A : H →ₗ.[ℂ] H) : Measure ℝ :=
  Measure.sum fun lam : ℝ => multiplicity A lam • Measure.dirac lam

def positivePointMeasure (A : H →ₗ.[ℂ] H) : Measure ℝ :=
  Measure.sum fun lam : ℝ =>
    if 0 < lam then multiplicity A lam • Measure.dirac lam else 0

/-- The zero and threshold atoms are explicitly excluded. No residual exclusion. -/
def positiveSubquarterMeasure (A : H →ₗ.[ℂ] H) : Measure ℝ :=
  Measure.sum fun lam : ℝ =>
    if 0 < lam ∧ lam < 1 / 4 then multiplicity A lam • Measure.dirac lam else 0

/-- The operator-theoretic discrete spectrum excludes embedded eigenvalues.
This is separate from the full L2 point spectrum used by the paper. -/
def IsIsolatedFiniteMultiplicityEigenvalue (A : H →ₗ.[ℂ] H) (lam : ℝ) : Prop :=
  IsEigenvalue A lam ∧ FiniteDimensional ℂ (eigenspace A lam) ∧
    ∃ ε : ℝ, 0 < ε ∧ realSpectrum A ∩ Ioo (lam - ε) (lam + ε) = {lam}

/-- Weyl essential real spectrum for a self-adjoint operator. -/
def essentialRealSpectrum (A : H →ₗ.[ℂ] H) : Set ℝ :=
  realSpectrum A \ {lam | IsIsolatedFiniteMultiplicityEigenvalue A lam}

/-- The part of A on V. Its domain requires both x and Ax in V; no invariant
subspace claim is built in. A separate reducing-subspace theorem gives self-adjointness. -/
def partGraph (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) : Submodule ℂ (V × V) :=
  A.graph.comap (V.subtype.prodMap V.subtype)

theorem partGraph_singleValued (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) :
    GraphSingleValued (partGraph A V) := by
  intro p hp hz
  apply Subtype.ext
  have hh : ((p.1 : H), (p.2 : H)) ∈ A.graph := hp
  exact A.graph_fst_eq_zero_snd hh (congrArg Subtype.val hz)

def part (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) : V →ₗ.[ℂ] V :=
  operatorFromGraph (partGraph A V) (partGraph_singleValued A V)

/-- Infimum of the true resolvent spectrum of the part on V. Lower boundedness
and nonemptiness are mathematical obligations, not definition fields. -/
def spectralBottomOn (A : H →ₗ.[ℂ] H) (V : Submodule ℂ H) : ℝ :=
  sInf (realSpectrum (part A V))

end WP.V5.Task2.CriticalMoving.PartialSpectral
