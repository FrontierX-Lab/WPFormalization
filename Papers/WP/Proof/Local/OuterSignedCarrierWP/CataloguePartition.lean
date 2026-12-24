import Papers.WP.Proof.Critical.TrueCutExpectation.Catalogue

/-! Once-only numerical classification of ACTUAL cut Windows, for an
arbitrary actual NN weight. Isomorphisms are a predicate, not counted as
an extra finite cover. T.orbitMem is never used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical ENNReal BigOperators
namespace WP.V5.OuterSigned
open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicCusps
variable {P:PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
  {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
  (T:MulticurveTopology.{u,v,w,z} G H)(hcA:CompleteAmbient A){g n r:ℕ}{W:ℝ}
  (X:G.Moduli g n (fun _=>0))
  (beta:Fin n≃ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

/-- This arbitrary-weight identity preserves every original actual Window
exactly once. It applies in particular to the full legitimate-root count;
no full-Aut root selector or new geometric class assignment is assumed. -/
theorem actual_window_catalogue_partition
    (weight:Window (A.model g n X) r W→ℝ≥0∞) :
    (∑'sigma,weight sigma)=
      ∑o:T.Orbit g n r,∑'sigma:Window (A.model g n X) r W,
        if Nonempty ((descriptor (A.model g n X) (hcA g n X)
          (chosenSourceLift (A.model g n X).surface) beta sigma).Isomorphism (T.cut o))
        then weight sigma else 0 := by
  conv_rhs=>rw [←tsum_fintype (L:=SummationFilter.unconditional _),ENNReal.tsum_comm]
  apply tsum_congr
  intro sigma
  rw [tsum_fintype]
  obtain ⟨o,ho,huniq⟩:=WP.V5.Stage1.TrueCutExpectation.exists_unique_catalogue A T hcA X beta sigma
  symm
  rw [Finset.sum_eq_single o]
  · exact ite_eq_left ho
  · intro p _hp hpo
    exact ite_eq_right (fun hp=>hpo (huniq p hp))
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ o))

end WP.V5.OuterSigned
