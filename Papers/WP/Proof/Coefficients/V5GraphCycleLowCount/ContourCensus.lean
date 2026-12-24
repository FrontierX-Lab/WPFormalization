import Papers.WP.Proof.Coefficients.V5GraphCycleLowCount.TreeContour

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma contour_darts_perm {r : V} (p : G.Walk r r) (hc : ∀ d : G.Dart,p.darts.count d=1) :
    p.darts.Perm (univ.toList:List G.Dart) := by
  apply List.perm_iff_count.mpr
  intro d
  rw [hc d,List.Nodup.count (Finset.nodup_toList _)]
  simp

lemma contour_length {r : V} (p : G.Walk r r) (hc : ∀ d : G.Dart,p.darts.count d=1)
    (hG : G.IsTree) : p.length=2*(Fintype.card V-1) := by
  have hh := (contour_darts_perm p hc).length_eq
  rw [Walk.length_darts,Finset.length_toList,Finset.card_univ,G.dart_card_eq_twice_card_edges] at hh
  have he := hG.card_edgeFinset
  omega

lemma contour_sum_darts {r : V} (p : G.Walk r r) (hc : ∀ d : G.Dart,p.darts.count d=1)
    (F : G.Dart→ℝ) : (p.darts.map F).sum=∑ d : G.Dart,F d := by
  have hh := ((contour_darts_perm p hc).map F).sum_eq
  simpa using hh

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma walk_fst_sum_range {u v : V} (p : G.Walk u v) (F : V→ℝ) :
    (p.darts.map (fun d => F d.fst)).sum=∑ i∈range p.length,F (p.getVert i) := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.darts_cons,List.map_cons,List.sum_cons,Walk.length_cons,sum_range_succ']
    simp only [Walk.getVert_zero,Walk.getVert_cons_succ]
    rw [ih]
    exact add_comm _ _

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma walk_edge_sum_range {u v : V} (p : G.Walk u v) (f : V→ℝ) :
    (p.darts.map (fun d => (f d.snd-f d.fst)^2)).sum=
      ∑ i∈range p.length,(f (p.getVert (i+1))-f (p.getVert i))^2 := by
  induction p with
  | nil => simp
  | @cons a b c hab q ih =>
    rw [Walk.darts_cons,List.map_cons,List.sum_cons,Walk.length_cons,sum_range_succ']
    simp only [Walk.getVert_zero,Walk.getVert_cons_succ]
    rw [ih]
    exact add_comm _ _

end WP.V5.CoefficientsVolume.GraphCycleLowCount
