import Papers.WP.Proof.Local.ActualCutFibres.CutScalar
import Papers.WP.Proof.Local.RootedCutSymmetry.Actual

/-! The actual root-component product, with a genuinely descended scalar on
each component. Invariance uses the proved actual cut vertex action and the
intrinsic PSL scalar invariance; no loop flip or finite index is removed. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
open Set MeasureTheory
open scoped ENNReal BigOperators
universe u v w z
namespace WP.V5.ActualCutFibres
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.DecoratedCutCandidate WP.Critical WP.V5.DecoratedRootedSymmetry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.Stage1.CarrierCut
variable {Ppsi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ppsi}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc}
  (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  {T : MulticurveTopology.{u,v,w,z} G H} {g n r q : ℕ}
  (K : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)
  (o : RootedOrbits T K U h (g:=g) (n:=n))
  (Phi : Fin q → {Gamma : SurfaceGroup // (interior (CoreCover.coreDomain Gamma.val.group)).Nonempty} → ℝ≥0∞)
  (hPhi : ∀ i Gamma Delta a,
    Gamma.val.val.group.map (MulAut.conj a).toMonoidHom = Delta.val.val.group → Phi i Gamma=Phi i Delta)

def rootVertex (i : Fin q) : Fin (T.cut o.val).components :=
  (selectedIsomorphism T K U h o).vertexEquiv.symm i

def rootProduct (t : CutModuli (W0:=W0) (o:=o.val) S) : ℝ≥0∞ :=
  ∏ i∈U, componentScalar W0 S o.val (Phi i) (hPhi i) (rootVertex K U h o i) t

/-- Explicit composition helper: actual TOTAL quotient Borel proofs must be
supplied independently. No mere per-slice or native-gauge measurability suffices. -/
theorem rootProduct_measurable_of_total
    (hTotal : ∀ i∈U, TotalScalarBorelTarget
      (pieceReference W0 o.val (rootVertex K U h o i)) (Phi i) (hPhi i)
        (zeroSlots o.val (rootVertex K U h o i))) :
    Measurable (fun t : CutModuli (W0:=W0) (o:=o.val) S => rootProduct W0 S K U h o Phi hPhi t) := by
  apply Finset.measurable_prod
  intro i hi
  exact componentScalar_measurable_of_total W0 S o.val (Phi i) (hPhi i)
    (rootVertex K U h o i) (hTotal i hi)

/-- Source-faithful actual finite-action step. Root components are fixed by
true cut rigidity, while the conjugacy of each underlying component group
handles every allowed loop-side relabelling. The index stays untouched. -/
theorem rootProduct_invariant (hK : K.Connected) (hU : U.Nonempty)
    (hlarge : 2*genusDeficit r q U h+(Finset.univ\U).card+16 ≤ g) :
    InvariantObservable W0 S o.val (rootProduct W0 S K U h o Phi hPhi) := by
  intro t u htu
  obtain ⟨_hlen,a,hcomponents⟩ := htu
  have hfix := actual_cut_vertices_fixed T K hK U hU h hlarge o a
  unfold rootProduct
  apply Finset.prod_congr rfl
  intro i _hi
  let c := rootVertex K U h o i
  have hdata : ∃ (rho : PieceRepresentation W0 o.val t.1.val c)
      (sigma : PieceRepresentation W0 o.val u.1.val (a.vertexEquiv c)) (b : PSL2),
      representedBy W0 S o.val t c rho ∧ representedBy W0 S o.val u (a.vertexEquiv c) sigma ∧
        (BorderedWP.markedImage rho).val.group.map (MulAut.conj b).toMonoidHom =
          (BorderedWP.markedImage sigma).val.group := by
    obtain ⟨rho,sigma,b,hr,hs,hg,_hp⟩ := hcomponents c
    exact ⟨rho,sigma,b,hr,hs,hg⟩
  rw [hfix c] at hdata
  obtain ⟨rho,sigma,b,hr,hs,hg⟩ := hdata
  rw [componentScalar_of_representedBy W0 S o.val (Phi i) (hPhi i) c t rho hr,
    componentScalar_of_representedBy W0 S o.val (Phi i) (hPhi i) c u sigma hs]
  exact hPhi i _ _ b hg

end WP.V5.ActualCutFibres
