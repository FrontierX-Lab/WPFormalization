import Papers.WP.Proof.Spectral.Huang.Detector.ActualTruncatedTrace

/-! Literal actual geometric trace and common width-one cutoff. -/

noncomputable section
set_option autoImplicit false
universe u v w
namespace WP.V5.AmbientSpectral
open WP.External WP.External.HyperbolicPacking WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Spectral Set MeasureTheory Polynomial
open DetectorProof
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
 {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
 {hc : CompleteAmbient A} (B : SourceBundle A hc) (W : ClassicalWPSource B)

def sourceCutoffSet (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (Y : ℝ) : Set (A.model g n X).surface.Point :=
  {p | ∀j : Fin n,∀x y : ℝ,∀hy : 0<y,Y<y →
    B.pointIsometry g n hs X p ≠ fullCuspPoint ((W.typeData g n hs).sourceCusps X) j x y hy}

def geometricCutoffTrace (g n : ℕ) (hs : WP.Stable g n) (X : G.Moduli g n (fun _=>0))
    (b : HuangBump) (Q : ℕ) (p : Polynomial ℝ) (L : ℝ) : ℝ :=
  ∫z in sourceCutoffSet A B W g n hs X (truncationHeight L Q),
    diagonalKernel (A.model g n X).surface (huangPolynomialTest b (Polynomial.X*p)) z
      ∂(A.model g n X).surface.area

end WP.V5.AmbientSpectral
