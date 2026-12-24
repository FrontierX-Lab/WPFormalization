import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.WholeBlob

/-! Exact full finite states, not only node-angle observations. No new
trajectory or ambient geometry is introduced. -/
noncomputable section
namespace WP.V5.Brownian.BC.BoundaryPayload
open Common FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

/-- Once the actual trace enters a finite side tree, the whole decorated
finite state and its inherited label are independent of the ambient Code. -/
theorem traceFrom_finite_sameCode (c d : Code) (t : AngleTree) (L : ℝ) (p : List Bool) :
    traceFrom c (.finite t,L) p=traceFrom d (.finite t,L) p := by
  induction p generalizing t L with
  | nil => rfl
  | cons b p ih =>
    cases t with
    | nil =>
      simp only [traceFrom,List.foldl_cons,nextState,Option.bind_some,Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl),List.foldl_fixed' (fun _ => rfl)]
    | node ab l r =>
      cases b
      · simpa [traceFrom,List.foldl_cons,nextState] using
          ih l (L + leftLabelIncrement ab.1 ab.2)
      · simpa [traceFrom,List.foldl_cons,nextState] using
          ih r (L + rightLabelIncrement ab.1 ab.2)

end WP.V5.Brownian.BC.BoundaryPayload
