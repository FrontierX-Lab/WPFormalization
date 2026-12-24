import Papers.WP.Proof.Geometry.PositiveSimpleFirstMoment.Waist

set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
universe u v w
namespace WP.V5.Stage1.SimpleTruncatedMoments
open Set MeasureTheory WP.External WP.Task2.CoefficientsWindows

/-- Full original positive-repetition weight on the CLOSED source interval. -/
def lengthTest (W : ℝ→ℝ) (d Tmax : ℝ) : ℝ→ℝ :=
  (Icc d Tmax).indicator (simpleWaistWeight W)

/-- The literal original finite unoriented simple-primitive curve sum. -/
def statistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) (W : ℝ→ℝ) (d Tmax : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  WP.V5.Stage1.SimpleFirstMean.simpleSum H X Tmax (lengthTest W d Tmax)

/-- The original source normalization; arbitrary initial g=0 is harmless. -/
def normalizedStatistic {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    (H : HyperbolicCurveGeometry.{u,v,w} G) (W : ℝ→ℝ) (d Tmax : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) : ℝ :=
  statistic H W d Tmax X/(g : ℝ)

/-- The SAME source mu_s as the completed first mean and two-cap leading
second moment: P=2pi², x=XR(densityY lambda), both physical conventions intact. -/
def limitMean (P : PsiTheory) (G : WeilPeterssonGeometry.{u,v} P)
    (lam : ℝ) (W : ℝ→ℝ) (d Tmax : ℝ) : ℝ :=
  lam/((2*Real.pi^2)*XR (densityY lam))*
    ∫t in Icc d Tmax,simpleWaistWeight W t*t*boundaryFactor (densityY lam) t*
      (planarCapSeries P G t (XR (densityY lam))).re

end WP.V5.Stage1.SimpleTruncatedMoments
