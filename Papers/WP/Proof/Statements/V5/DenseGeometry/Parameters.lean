import Papers.WP.Proof.RandomGeometry.GeneralPlanarDensityWeights
import Papers.WP.Proof.RandomGeometry.PrimitivePlanarTypeComparison
import Papers.WP.Proof.Statements.Intensities

/-! Exact scalar parameters for v5 Sections 17--18. These use the existing
numerical intersection theory and its genuine genus-zero volume series.
The geometric bridge to a WP realization remains the existing project boundary.
No hyperbolic surface, Sobolev space, Laplacian or probability law is invented. -/
noncomputable section
namespace WP.V5.DenseGeometry
open WP.RandomGeometry Filter
open scoped Topology

/-- The paper's fixed physical normalization P=2pi². -/
def physicalP : ℝ := 2 * Real.pi ^ 2

/-- M_a(x), indexed as k=j+2 so that every summand has k>=2. -/
def areaMoment (P : PsiTheory) (a x : ℝ) : ℝ :=
  ∑' j : ℕ, Real.rpow ((j : ℝ) + 1) a * generalPlanarTypeWeight P (j + 2) x

/-- Equation 17.1. The type weights are the actual existing volume-model weights. -/
def supercriticalScale (P : PsiTheory) (g n : ℕ) : ℝ :=
  physicalP * Real.sqrt (pantsScale g n * areaMoment P 2 (primitiveSaddleX g n))

/-- The endpoint deficit at the exact integer saddle. -/
def denseEpsilon (g n : ℕ) : ℝ := 1 - primitiveSaddleX g n / xCritical

/-- The paper's Q, using the already defined exact saddle. -/
def denseQ (g n : ℕ) : ℝ := primitivePlanarEffectiveScale g n

/-- S=sqrt(Q M_2). -/
def denseS (P : PsiTheory) (g n : ℕ) : ℝ :=
  Real.sqrt (denseQ g n * areaMoment P 2 (primitiveSaddleX g n))

/-- The cap overlap parameter eta; this is unrelated to the cusp-zero form infimum. -/
def denseEta (g n : ℕ) : ℝ := ((n : ℝ) * Real.rpow (denseEpsilon g n) (3 / 2 : ℝ))⁻¹

/-- Dense growth has no upper restriction on the cusp count. -/
def DenseGrowth (n : ℕ → ℕ) : Prop :=
  Tendsto (fun g : ℕ => (n g : ℝ) / (g : ℝ)) atTop atTop

/-- Equation 18.1 means n(log g)^4/g^3 tends to infinity. -/
def CollapseWindow (n : ℕ → ℕ) : Prop :=
  Tendsto (fun g : ℕ => (n g : ℝ) * Real.log (g : ℝ) ^ 4 / (g : ℝ) ^ 3)
    atTop atTop

/-- Equation 18.6. This is only the stated sufficient growth condition. -/
def PersistenceWindow (P : PsiTheory) (n : ℕ → ℕ) : Prop :=
  Tendsto (fun g : ℕ => Real.log ((n g : ℝ) + 2) ^ 10 /
    (denseEpsilon g (n g) ^ 3 * denseS P g (n g))) atTop (𝓝 0)

/-- Exact scalar score, for the physical waist length ell of a k-cusp cap. -/
def capScore (P : PsiTheory) (g n k : ℕ) (ell : ℝ) : ℝ :=
  denseS P g n * ell / ((k : ℝ) - 1)

/-- The mark epsilon(k-1), with signed real arithmetic before subtraction. -/
def capMark (g n k : ℕ) : ℝ := denseEpsilon g n * ((k : ℝ) - 1)

/-- Equation 17.4; C_M is the fixed density-dependent cutoff constant. -/
def supercriticalCutoffs (Q C_M : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ :=
  (Real.rpow Q (-1 / 10 : ℝ), Real.rpow Q (-1 / 20 : ℝ),
   C_M * Real.log (Q + 2), Real.rpow Q (1 / 20 : ℝ),
   Real.rpow Q (1 / 20 : ℝ) / Real.sqrt Q)

/-- Equation Q.2, retaining the growing cusp threshold K=C_1 L/epsilon. -/
def denseProofCutoffs (P : PsiTheory) (g n : ℕ) (C_1 : ℝ) :
    ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let L := Real.log ((n : ℝ) + 2)
  (L, L⁻¹, Real.rpow L (-1 / 2 : ℝ), L ^ 2,
    L ^ 2 / denseS P g n, C_1 * L / denseEpsilon g n)

/-- Equation P.2. These choices precede sampling and concern the subcubic case. -/
def denseCollapseCutoffs (P : PsiTheory) (g n : ℕ) : ℝ × ℝ × ℝ :=
  let K := (denseEpsilon g n)⁻¹
  let waist := K / denseS P g n
  (K, waist, Real.rpow waist (-1 / 2 : ℝ))

/-- The actual scalar endpoint functions in Q.1 and R.3. -/
def endpointRho (x : ℝ) : ℝ := r (inverseY x)
def endpointZ (x : ℝ) : ℝ := Z (inverseY x)

/-- The kernel endpoint bounds, expressed as an ordinary scalar predicate. -/
def EndpointBounds (c C x : ℝ) : Prop :=
  let eps := 1 - x / xCritical
  c * Real.sqrt eps ≤ endpointRho x ∧
  endpointRho x ≤ C * Real.sqrt eps ∧
  c * Real.rpow eps (5 / 4 : ℝ) ≤ endpointZ x ∧
  endpointZ x ≤ C * Real.rpow eps (5 / 4 : ℝ) ∧
  |x * deriv (fun z => Real.log (endpointRho z)) x| +
    |x * deriv (fun z => Real.log (endpointZ z)) x| ≤ C / eps

end WP.V5.DenseGeometry
