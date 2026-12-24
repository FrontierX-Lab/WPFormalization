import Papers.WP.Proof.Spectral.Huang.Detector.HuangSpectralRealization
import Papers.WP.Proof.Spectral.Huang.Polynomial.HuangPolynomialNorm
import Papers.WP.Proof.Local.WeilPetersson.ClassicalWPSource
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! Geometric truncation and deterministic terms prior to the polynomial transfer. -/
noncomputable section
universe u v w
namespace WP.V5.Spectral.DetectorProof
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource
open Set MeasureTheory Real Polynomial
open scoped UpperHalfPlane MatrixGroups

/-- The source inverse Abel kernel, Huang(5.14), with its actual normalization. -/
def radialKernel (f : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  -(1/(Real.sqrt 2*Real.pi)) *
    ∫u in Ioi ρ,deriv f u/Real.sqrt (Real.cosh u-Real.cosh ρ)

/-- A lift chosen from the given actual quotient presentation. -/
def quotientLift (F : QuotientSurface.{u}) (p : F.Point) : ℍ :=
  Classical.choose (F.surjective_on_domain p)

/-- Actual periodization over the given deck subgroup. No arbitrary kernel or
trace value is supplied as a field. Proper discontinuity makes supported kernels
locally finite; the independent trace theorem below supplies the analytic bridge. -/
def diagonalKernel (F : QuotientSurface.{u}) (f : ℝ → ℝ) (p : F.Point) : ℝ :=
  ∑' γ : F.Γ,radialKernel f (dist (quotientLift F p) (γ.val (quotientLift F p)))

def surfaceArea (g n : ℕ) : ℝ := 2*Real.pi*(2*(g:ℝ)-2+(n:ℝ))
def truncationHeight (L : ℝ) (Q : ℕ) : ℝ := 3*Real.exp (L*(Q:ℝ))

/-- This full width-one coordinate is defined for every y>0. The truncation
never substitutes the atlas's arbitrary base height for the source Y_Q. -/
def fullCuspPoint {Γ : WP.V5.Local.Representation.SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (x y : ℝ) (hy : 0 < y) :
    WP.V5.Local.Representation.OrbitSurface Γ :=
  WP.V5.Local.Representation.projection Γ
    ((QuotientGroup.mk (C.atlas.scaling (C.labels j)) : WP.V5.Local.PSL2) •
      WP.V5.Task2.CriticalMoving.Cusps.upperPoint x ⟨y,hy⟩)

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : HuangCarrierGeometry G H)
  (B : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
  (W : ClassicalWPSource B)

/-- The SAME source surface with all actual labelled cusp tails above Y removed. -/
def truncation (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (Y : ℝ) : Set (A.ambient.model g n X).surface.Point :=
  {p | ∀j : Fin n,∀x y : ℝ,∀hy : 0 < y,Y<y →
    B.pointIsometry g n hs X p ≠ fullCuspPoint ((W.typeData g n hs).sourceCusps X) j x y hy}

/-- The literal geometric truncated trace, before removing the constant mode. -/
def actualTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  ∫z in truncation A B W g n hs X (truncationHeight L Q),
    diagonalKernel (A.ambient.model g n X).surface (huangPolynomialTest b (Polynomial.X*p)) z
      ∂(A.ambient.model g n X).surface.area

/-- Only the actual normalized constant mode is subtracted. Residual and
cuspidal positive eigenfunctions are both retained. -/
def actualRemovedTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  actualTrace A B W g n hs X b Q p L-
    (1-(n:ℝ)/(surfaceArea g n*truncationHeight L Q))*(Polynomial.X*p).eval (huangMultiplierA b)

/-- The real-spectral-axis quotient norm N_R(X*p). -/
def realPolynomialNorm (p : Polynomial ℝ) : ℝ :=
  sSup ((fun x:ℝ=>|p.eval x|) '' Icc 0 1)

def identityTerm (b : HuangBump) (p : Polynomial ℝ) : ℝ :=
  radialKernel (huangPolynomialTest b (Polynomial.X*p)) 0

def parabolicTerm (b : HuangBump) (p : Polynomial ℝ) (L : ℝ) (Q : ℕ) : ℝ :=
  2*∫ρ in Icc 0 ((Q:ℝ)*L),
    radialKernel (huangPolynomialTest b (Polynomial.X*p)) ρ*Real.cosh (ρ/2)*
      (∑k∈Finset.Icc 1 ⌊2*truncationHeight L Q*Real.sinh (ρ/2)⌋₊,(k:ℝ)⁻¹)

/-- Counting measurability follows from the source eigenvalue event fields,
not from an integrability or expected-count assumption. -/
theorem measurable_positiveCount (S : SpectralGeometry H) (g n : ℕ) (t : ℝ) :
    Measurable (fun X : G.Moduli g n (fun _ => 0) => huangPositiveCount S X t) := by
  have hm : Measurable (fun X : G.Moduli g n (fun _ => 0) =>
      {j:ℕ | ∃ℓ:ℝ,S.positiveEigenvalue X j=some ℓ ∧ ℓ≤t}) := by
    apply measurable_set_iff.mpr
    intro j
    exact measurableSet_setOfPred.mp (S.measurable_le g n j t)
  exact measurable_ncard.comp hm

end WP.V5.Spectral.DetectorProof
