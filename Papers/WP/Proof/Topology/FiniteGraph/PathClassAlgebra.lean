import Papers.WP.Proof.Topology.FiniteGraph.LocalPathGeneration

noncomputable section
namespace WP.Topology.PathClassAlgebra
variable {X : Type*} [TopologicalSpace X]
open Path.Homotopic.Quotient
local notation "Q" => Path.Homotopic.Quotient

lemma symm_trans_eq {a b c : X} (q : Q a b) (r : Q b c) :
    (q.trans r).symm = r.symm.trans q.symm := by
  induction q using Path.Homotopic.Quotient.ind with | mk q =>
  induction r using Path.Homotopic.Quotient.ind with | mk r =>
  exact congrArg Path.Homotopic.Quotient.mk (Path.trans_symm q r)

/-- Cancellation of partial segments of one actual path, at the level of
endpoint-fixed homotopy classes. -/
lemma close_subpaths {a b x : X} (γ : Path a b) (s t u v : unitInterval)
    (p : Q x (γ s)) (q : Q x (γ t)) :
    (p.trans (mk (γ.subpath s u))).trans
      ((mk (γ.subpath u v)).trans (q.trans (mk (γ.subpath t v))).symm) =
    p.trans ((mk (γ.subpath s t)).trans q.symm) := by
  rw [symm_trans_eq,← mk_symm,Path.symm_subpath]
  simp only [trans_assoc]
  rw [← trans_assoc (mk (γ.subpath u v)),Path.Homotopic.mk_subpath_trans_mk_subpath,
    ← trans_assoc (mk (γ.subpath s u)),Path.Homotopic.mk_subpath_trans_mk_subpath]

end WP.Topology.PathClassAlgebra
