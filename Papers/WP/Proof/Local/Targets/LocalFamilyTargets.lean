import Papers.WP.Proof.Local.Targets.WPBallSampling

/-! Full new-paper target propositions, rather than a false universal
theorem about arbitrary abstract WP interfaces. G.wpMeasure is currently
constrained only by total volumes; no actual FN/orbifold symplectic measure
identification is implemented. No inhabitant of these target propositions is
provided. Existence, uniqueness, all limits and L² concentration are conclusions
inside the targets, never fields or selected replacement laws. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open scoped UpperHalfPlane MatrixGroups NNReal Topology
open Set MeasureTheory Filter
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.External
open WP.External.HyperbolicPacking WP.V5.MeasuredGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- Ratio is formed in ℝ. Initial genus-zero terms cause no Nat subtraction
or division convention problem; a sequence with g→∞ is eventually positive. -/
def cuspDensity (g n : ℕ) : ℝ := (n : ℝ) / (g : ℝ)

/-- Full annealed convergence predicate for one candidate law, with every
stable sequence and every fixed finite radius quantified after the law.
This is a target predicate, not an assumption added to a paper theorem. -/
def AnnealedAt (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (lam : ℝ) (L : Measure (HyperbolicClass C)) : Prop :=
  IsProbabilityMeasure L ∧
  ∀ (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k)),
    (∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0) →
    Tendsto g atTop atTop →
    Tendsto (fun k => cuspDensity (g k) (n k)) atTop (𝓝 lam) →
    ∀ r : ℝ≥0,
      Tendsto (fun k => WP.V5.Local.Factorial.totalVariationDistance
        (wpBallLaw B C (g k) (n k) (hs k) r) (ballLaw C L r)) atTop (𝓝 0)

/-- Exact equation (20.1), including existence and uniqueness of the
unframed complete hyperbolic law. No uniqueness of a framed PSL law is asserted.
The underlying state permits infinite-area quotients. -/
def LocalTVTarget (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃! L : Measure (HyperbolicClass C), AnnealedAt B C lam L

/-- The literal L²(WP) assertion: the error belongs to L² at each sample,
including its strong measurability, and its squared expectation tends to zero. F ranges over all bounded
Borel functions, not only continuous or Lipschitz functions. -/
def QuenchedAt (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (lam : ℝ) (L : Measure (HyperbolicClass C)) : Prop :=
  ∀ (g n : ℕ → ℕ) (hs : ∀ k, WP.Stable (g k) (n k)),
    (∀ k, G.wpMeasure (g k) (n k) (fun _ => 0) univ ≠ 0) →
    Tendsto g atTop atTop →
    Tendsto (fun k => cuspDensity (g k) (n k)) atTop (𝓝 lam) →
    ∀ (r : ℝ≥0) (F : CompactGHP → ℝ), Measurable F →
      (∃ M : ℝ, ∀ b, |F b| ≤ M) →
      (∀ k, MemLp (fun X =>
        (spatialAverage B C (g k) (n k) (hs k) X r F -
          ∫ s, F (hyperbolicBall C s r) ∂L)) 2 (wpProbability G (g k) (n k))) ∧
      Tendsto (fun k => ∫ X,
        (spatialAverage B C (g k) (n k) (hs k) X r F -
          ∫ s, F (hyperbolicBall C s r) ∂L) ^ 2
        ∂wpProbability G (g k) (n k)) atTop (𝓝 0)

/-- Equations (20.1)--(20.2) with one and the same law. Its existence and
uniqueness and the quenched limit are all inside the conclusion. This target
does not introduce an interface field containing the paper's concentration. -/
def LocalQuenchedTarget (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry) : Prop :=
  ∀ lam : ℝ, 0 < lam → ∃! L : Measure (HyperbolicClass C),
    AnnealedAt B C lam L ∧ QuenchedAt B C lam L

end WP.V5.Local.Statements
