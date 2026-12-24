import Papers.WP.Proof.Local.Targets.MeasuredQuotientDefinitions

/-! Exact sampling on the original source: first G.wpProbability, then the
same surface's physical area root, then its restricted ambient measured ball.
No random ball observable or replacement probability source is a field. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe v w
open scoped UpperHalfPlane MatrixGroups NNReal
open Set MeasureTheory Topology
namespace WP.V5.Local.Statements
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.External
open WP.External.HyperbolicPacking WP.V5.MeasuredGeometry

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{0,v} P}
  {H : HyperbolicCurveGeometry.{0,v,w} G}
  {A : AmbientRealization H} {hcomplete : CompleteAmbient A}

/-- The point p is the original ambient source point. The isometry is fixed
by the same universal covering projection, never selected as an observable. -/
def sourcePointBall (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (r : ℝ≥0) (p : (A.model g n X).surface.Point) : CompactGHP :=
  quotientBallAt C (B.group g n hs X) (B.pointIsometry g n hs X p) r

def sourceBallLaw (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (r : ℝ≥0) : Measure CompactGHP :=
  (B.sourceAreaRootLaw g n X).map (sourcePointBall B C g n hs X r)

def wpBallLaw (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (r : ℝ≥0) : Measure CompactGHP :=
  (wpProbability G g n).bind (fun X => sourceBallLaw B C g n hs X r)

/-- Classical variable-group area-rooting/quotient Borel dictionary. The
source group is fixed by B; the result concerns the actual formula above. -/
def spatialAverage (B : SourceBundle A hcomplete) (C : QuotientClassicalGeometry)
    (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _ => 0))
    (r : ℝ≥0) (F : CompactGHP → ℝ) : ℝ :=
  ((A.model g n X).surface.area univ).toReal⁻¹ *
    ∫ p, F (sourcePointBall B C g n hs X r p) ∂(A.model g n X).surface.area

end WP.V5.Local.Statements
