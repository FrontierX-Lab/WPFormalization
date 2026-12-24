import Papers.WP.Proof.Local.RecoveredSignedKernel.Isomorphism
import Papers.WP.Proof.Combinatorics.RootedClasses.Bijection
import Papers.WP.Proof.Local.SourceSlotRealization.Actual

/-! Genuine source-pattern covariance of the SAME actual cut kernel.
All physical lengths, original cusp labels and loop halfsides are retained. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.RecoveredSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.TupleIntegral
open WP.V5.RawFibre WP.V5.SourceSlotRealization WP.V5.Local.CutSlot
open WP.V5.Stage1.CutBoundary WP.V5.BoundaryRelabelProposal.Actual WP.Critical
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}{A:AmbientRealization H}{hc:CompleteAmbient A}
  {SB:SourceBundle A hc}(W0:ClassicalWPSource SB)(S:ClassicalBorderedSlices W0)
  (F:FibreFamily G)
  (hF:∀(g n:ℕ)(st:WP.Stable g n)(L:Fin n→ℝ)(hL:∀i,0≤L i)
    (R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j)
    (rho:MarkedRepresentation (W0.typeData g n st).referencePeripheral L),
    F g n st L hL R hR j hj f
      ((S.typeSource g n st).toOriginal L hL (toModuli rho))=
      WP.V5.ActualSignedFibre.signedFibre
        (WP.V5.ActualCutFibres.representedCoreGroup
          (W0.typeData g n st).referencePeripheral L rho) R j (extendWindowTest f.val))

open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedGenus WP.V5.ActualCutFibres
variable (T:MulticurveTopology.{u,v,w,z} G H){g n k:ℕ}(p:SlotPattern k)
  (h:Fin (Fintype.card (Vertex p))→ℕ)
  (hLarge:2*genusDeficit (Fintype.card p.Edge) (Fintype.card (Vertex p))
    {root p} h+(Finset.univ\{root p}).card+16≤g)

include hF hLarge in
/-- For EACH original labelled source pattern, the actual signed root WP
kernel sums across ALL stable exterior genera and EVERY original cusp label
exactly once. The old true full-assignment bijection is reused; no class
count or genus/cusp result is assumed. This includes n=0, before division
by n or the later P coefficient rewrite. Edge and loop factors stay intact. -/
theorem actual_signed_pattern_all_allocations (a:ℕ)(x:Fin (Fintype.card p.Edge)→ℝ)
    (hx:∀e,0≤x e)(R:ℝ)(hR:0≤R)(j:ℕ)(hj:0<j)(f:BorelWindowTest R j) :
    (∑o:RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n),
      if cutCuspHistogram (selectedCusps T (skeleton p) {root p} h o) (root p)=a then
        actualChildSignedFactor F (T.cut o.val) (T.cut_stable o.val)
          (rootVertex (skeleton p) {root p} h o (root p)) x hx R hR j hj f else 0)=
    ∑z:completeAssignments (skeleton p) {root p} h (g:=g) (n:=n),
      if cutCuspHistogram z.val.2 (root p)=a then
        actualChildSignedFactor F ((skeleton p).cutData z.val.1 z.val.2)
          ((Finset.mem_filter.mp z.property).2) (root p) x hx R hR j hj f else 0 := by
  let e:=completeAssignmentEquiv T (skeleton p) (skeleton_connected p)
    {root p} (by simp) h hLarge (g:=g) (n:=n)
  let weight:completeAssignments (skeleton p) {root p} h (g:=g) (n:=n)→ℝ:=fun z=>
    if cutCuspHistogram z.val.2 (root p)=a then
      actualChildSignedFactor F ((skeleton p).cutData z.val.1 z.val.2)
        ((Finset.mem_filter.mp z.property).2) (root p) x hx R hR j hj f else 0
  calc
    _=∑o:RootedOrbits T (skeleton p) {root p} h (g:=g) (n:=n),weight (e o):=by
      apply Finset.sum_congr rfl
      intro o _ho
      let I:=selectedIsomorphism T (skeleton p) {root p} h o
      have hi:=isomorphism_actual_signed_factor W0 S F hF I (T.cut_stable o.val)
        (rootVertex (skeleton p) {root p} h o (root p)) x hx R hR j hj f
      have hr:I.vertexEquiv (rootVertex (skeleton p) {root p} h o (root p))=root p:=
        I.vertexEquiv.apply_symm_apply (root p)
      rw [hr] at hi
      change (if cutCuspHistogram (selectedCusps T (skeleton p) {root p} h o) (root p)=a then
        actualChildSignedFactor F (T.cut o.val) (T.cut_stable o.val)
          (rootVertex (skeleton p) {root p} h o (root p)) x hx R hR j hj f else 0)=
        if cutCuspHistogram (selectedCusps T (skeleton p) {root p} h o) (root p)=a then
          actualChildSignedFactor F ((skeleton p).cutData
            (selectedGenus T (skeleton p) {root p} h o)
            (selectedCusps T (skeleton p) {root p} h o))
            (selectedAllocation_stable T (skeleton p) {root p} h o) (root p) x hx R hR j hj f else 0
      split_ifs
      · exact hi
      · rfl
    _=_:=Equiv.sum_comp e weight

end WP.V5.RecoveredSigned
