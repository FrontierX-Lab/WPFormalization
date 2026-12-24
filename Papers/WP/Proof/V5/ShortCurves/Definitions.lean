import Papers.WP.Proof.Spectral.PantsConsequences
import Papers.WP.Proof.Statements.Boundary
import Papers.WP.Proof.Tight.SeparatingGamma
import Papers.WP.Proof.RandomGeometry.PrimitiveSeparatingVolumeSum
import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensitySeries
import Papers.WP.Proof.Critical.CutUniformRegimeRate
import Papers.WP.Proof.Critical.CutCuspSeries

/-!
Faithful v5 statement initialization for the short-curve domain.

The actual WP/curve/topology families are the original public interfaces.
They are not replaced by freely chosen point processes or limiting-law fields.
Their common concrete realization is still a stage-two obligation. Definitions
below are explicit integrals, convergent-series expressions or real constants;
only theorem proofs are temporarily admitted in this Task2 proposal.
-/

noncomputable section
universe u v w z
namespace WP.V5.Task2.ShortCurves

open MeasureTheory Filter Set Asymptotics
open WP.External
open scoped Topology BigOperators Classical

/-- The exact integrated boundary profile in v5 Equation14.10. -/
def pantsBoundaryMass (Y L : ℝ) : ℝ :=
  2 * ∫ t : ℝ in (0)..L, t * WP.boundaryFactor Y t

/-- The absolute cusp-anchor constant in v5 Lemma14.6. -/
def residualAnchorConstant : ℝ := 4 * (1 + 8 * Real.pi)

/-- The waist threshold is an explicit real expression, not a spectral field. -/
def residualLengthThreshold (ε : ℝ) : ℝ :=
  ε / (24 * (1 + residualAnchorConstant * ε))

/-- Real cusp-allocation function for a genus-zero disk component. -/
def unstableDiskCuspSeries (z : ℝ) : ℝ :=
  ∑' q : ℕ, z ^ (q + 2) / (((q : ℝ) + 2) * ((q : ℝ) + 1))

/-- Real cusp-allocation function for a genus-zero annulus component. -/
def unstableAnnulusCuspSeries (z : ℝ) : ℝ :=
  ∑' q : ℕ, z ^ (q + 1) / ((q : ℝ) + 1)

/-- A planar side described by the actual one-edge cut, with no choice of a
preferred side. In genus zero both sides can be planar; this existential
predicate counts an unoriented curve only once. All cusp labels are retained. -/
def hasPlanarCuspSide {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} {X : G.Moduli g n (fun _ => 0)} (γ : H.Primitive g n X) (k : ℕ) : Prop :=
  ∃ o : T.Orbit g n 1, T.orbitMem o X (fun _ => γ) ∧
    ∃ S : Finset (Fin n), (T.cut o).PlanarSide 0 S ∧ S.card = k

/-- The all-genera planar-side curve count, counting each actual primitive
unoriented curve once even on a four-punctured sphere. -/
def planarCuspCount {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) (k : ℕ) (L : ℝ) : ℕ :=
  Nat.card {γ : H.Primitive g n X // hasPlanarCuspSide T γ k ∧ H.length γ ≤ L}


end WP.V5.Task2.ShortCurves
