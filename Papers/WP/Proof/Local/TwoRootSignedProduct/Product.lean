import Papers.WP.Proof.Local.TwoRootSignedProduct.FinitePi
import Papers.WP.Proof.Local.TwoRootWPProduct.Product
import Papers.WP.Proof.Local.RawRootedFibre.Objects

/-! Fixed physical-length signed factorization on the SAME actual G child
moduli. Actual integrability is supplied by the proved uniform window bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Local.TupleIntegral WP.V5.ActualSignedFibre WP.V5.SignedWP WP.V5.RawFibre
open WP.V5.CutSupport WP.V5.GenuineChildCut
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hcA : CompleteAmbient A}
  {SB : SourceBundle A hcA} (W0 : ClassicalWPSource SB) (S0 : ClassicalBorderedSlices W0)
  {n r : ℕ} (D : MulticurveCutData n r) (st : ∀c,WP.Stable (D.genus c) (D.boundaryCount c))

/-- Literal original signed source root on its own child moduli coordinate.
The existing complete boundary enumeration remains unchanged. -/
def signedCoordinate (R : ℝ) (j : ℕ) (f : WindowTuple R j→ℝ)
    (x : PositiveLengths r) (c : Fin D.components)
    (Y : G.Moduli (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)) : ℝ:=
  sameGSignedFibre (W0.typeData _ _ (st c)) (S0.typeSource _ _ (st c))
    (D.boundaryLengths x.val c) (cutLengthFace D x c).nonnegative R j (extendWindowTest f) Y

/-- The root integral is an actual unnormalized G-WP integral, before
cusp-first reindexing or coefficient normalization. -/
def signedRootIntegral (R : ℝ) (j : ℕ) (f : WindowTuple R j→ℝ)
    (x : PositiveLengths r) (c : Fin D.components) : ℝ:=
  ∫Y,signedCoordinate W0 S0 D st R j f x c Y
    ∂G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)

/-- Bounded Borel window tests genuinely give integrable root coordinates,
including order zero. No integral value is assumed as a source field. -/
theorem integrable_signedCoordinate (R : ℝ) (hR : 0≤R) (j : ℕ)
    (f : BorelWindowTest R j) (x : PositiveLengths r) (c : Fin D.components) :
    Integrable (signedCoordinate W0 S0 D st R j f.val x c)
      (G.wpMeasure (D.genus c) (D.boundaryCount c) (D.boundaryLengths x.val c)):=by
  obtain ⟨C,hC,hfC⟩:=f.property.2
  exact integrable_sameGSignedFibre (W0.typeData _ _ (st c)) (S0.typeSource _ _ (st c))
    _ (cutLengthFace D x c).nonnegative R hR j f.val f.property.1 C hC hfC

/-- TWO distinct signed child functionals factor over the literal full
pieceWP, with actual Bochner integrability and every other mass once.
The two root boundary vectors retain their SAME shared edge variables. -/
theorem actual_two_signed_component_WP_product (R S : ℝ) (hR : 0≤R) (hS : 0≤S)
    (j k : ℕ) (f : BorelWindowTest R j) (q : BorelWindowTest S k)
    (x : PositiveLengths r) (c d : Fin D.components) (hcd : c≠d) :
    Integrable (fun Y : PieceTuple (G:=G) D x.val=>
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d)) (pieceWP (G:=G) D x.val) ∧
    (∫Y : PieceTuple (G:=G) D x.val,
      signedCoordinate W0 S0 D st R j f.val x c (Y c)*
        signedCoordinate W0 S0 D st S k q.val x d (Y d) ∂pieceWP (G:=G) D x.val)=
      (∏v∈(Finset.univ.erase c).erase d,
        (G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v) univ).toReal)*
        signedRootIntegral W0 S0 D st R j f.val x c*
        signedRootIntegral W0 S0 D st S k q.val x d:=by
  let mu:=fun v : Fin D.components=>
    G.wpMeasure (D.genus v) (D.boundaryCount v) (D.boundaryLengths x.val v)
  let (v : Fin D.components) : IsFiniteMeasure (mu v):=
    ⟨lt_top_iff_ne_top.mpr (G.finite_volume _ _ _ (st v) (cutLengthFace D x v).nonnegative)⟩
  exact integrable_integral_pi_two mu c d hcd
    (signedCoordinate W0 S0 D st R j f.val x c)
    (signedCoordinate W0 S0 D st S k q.val x d)
    (integrable_signedCoordinate W0 S0 D st R hR j f x c)
    (integrable_signedCoordinate W0 S0 D st S hS k q x d)

end WP.V5.Stage1.PairSigned
