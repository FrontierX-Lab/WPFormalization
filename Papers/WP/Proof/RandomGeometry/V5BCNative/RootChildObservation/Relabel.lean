import Papers.WP.Proof.RandomGeometry.V5BCNative.HeadBlob.WindowTrace
import Papers.WP.Proof.RandomGeometry.V5BCNative.ComponentPruning.Pack

/-! The actual state-machine observation shifts ONLY the root-relative
label. Angles, validity, leaves and every stored finite side tree remain. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootChildObservation
open Common HeadBlob FirstCut ComponentPruning
open WP.V5.Brownian.BC.Geometry

lemma observeFrom_cons (c : Code) (s : TraceState) (L : ℝ) (b : Bool) (p : List Bool) :
    observeFrom c (s,L) (b::p)=(nextState c b s).bind
      (fun q => observeFrom c (q.1,L+q.2) p) := by
  cases hn : nextState c b s with
  | none =>
    simp only [observeFrom,traceFrom,List.foldl_cons,Option.bind_some,hn,Option.map_none,Option.bind_none]
    rw [List.foldl_fixed' (fun _ => rfl)]
    rfl
  | some q => simp only [observeFrom,traceFrom,List.foldl_cons,Option.bind_some,hn,Option.map_some]

lemma traceFrom_add_label (c : Code) (s : TraceState) (L A : ℝ) (p : List Bool) :
    traceFrom c (s,L+A) p=(traceFrom c (s,L) p).map (fun q => (q.1,q.2+A)) := by
  induction p generalizing s L with
  | nil => rfl
  | cons b p ih =>
    cases hn : nextState c b s with
    | none =>
      simp only [traceFrom,List.foldl_cons,Option.bind_some,hn,Option.map_none]
      rw [List.foldl_fixed' (fun _ => rfl)]
      rfl
    | some q =>
      have he : L+A+q.2=(L+q.2)+A := by ring
      simpa only [traceFrom,List.foldl_cons,Option.bind_some,hn,Option.map_some,he] using
        ih q.1 (L+q.2)

lemma observeFrom_add_label (c : Code) (s : TraceState) (L A : ℝ) (p : List Bool) :
    observeFrom c (s,L+A) p=(observeFrom c (s,L) p).map (fun q => (q.1,q.2+A)) := by
  unfold observeFrom
  rw [traceFrom_add_label]
  simp only [Option.map_map]
  rfl

lemma actual_finite_subtree_observation (c : Code) (a : List Bool) (t : AngleTree) (L : ℝ)
    (ha : trace c a=some (.finite t,L)) (p : List Bool) :
    (trace c (a++p)).map (fun q => (nodeAngles c q.1,q.2))=
      ((trace (.inl (packAngleTree t)) p).map
        (fun q => (nodeAngles (.inl (packAngleTree t)) q.1,q.2))).map (fun q => (q.1,q.2+L)) := by
  rw [trace_append c a p _ ha]
  change observeFrom c (.finite t,L) p=_
  rw [observeFrom_finite c (.inl (packAngleTree t)) t L p]
  have he := observeFrom_add_label (.inl (packAngleTree t)) (.finite t) 0 L p
  simp only [zero_add] at he
  rw [he]
  congr 1
  simp only [trace,initialState,decode_pack,observeFrom,traceFrom]

end WP.V5.Brownian.BC.RootChildObservation
