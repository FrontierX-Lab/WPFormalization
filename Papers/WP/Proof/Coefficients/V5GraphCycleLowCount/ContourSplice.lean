import Mathlib

set_option maxHeartbeats 4000000
noncomputable section
namespace WP.V5.CoefficientsVolume.GraphCycleLowCount
open SimpleGraph
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {r v w : V}

/-- Insert an actual out-and-back edge excursion at an already visited vertex. -/
def insertBacktrack (p : G.Walk r r) (hv : v∈p.support) (hvw : G.Adj v w) : G.Walk r r :=
  ((p.takeUntil v hv).append (hvw.toWalk.append hvw.symm.toWalk)).append (p.dropUntil v hv)

lemma insertBacktrack_dart_count (p : G.Walk r r) (hv : v∈p.support) (hvw : G.Adj v w) (d : G.Dart) :
    (insertBacktrack p hv hvw).darts.count d=p.darts.count d+
      (if d=⟨(v,w),hvw⟩ then 1 else 0)+(if d=⟨(w,v),hvw.symm⟩ then 1 else 0) := by
  have hh := congrArg (fun q : G.Walk r r => q.darts.count d) (p.take_spec hv)
  simp only [Walk.darts_append,List.count_append] at hh
  rw [←hh]
  simp only [insertBacktrack,Walk.darts_append,SimpleGraph.Adj.darts_toWalk,List.count_append,
    List.count_cons,List.count_nil]
  have ho : (⟨(v,w),hvw⟩ == d)=true ↔ d=(⟨(v,w),hvw⟩:G.Dart) := by rw [beq_iff_eq]; exact eq_comm
  have hb : (⟨(w,v),hvw.symm⟩ == d)=true ↔ d=(⟨(w,v),hvw.symm⟩:G.Dart) := by rw [beq_iff_eq]; exact eq_comm
  simp only [ho,hb]
  omega

lemma insertBacktrack_support (p : G.Walk r r) (hv : v∈p.support) (hvw : G.Adj v w) :
    ∀ x : V,x∈(insertBacktrack p hv hvw).support ↔ x∈p.support ∨ x=w := by
  intro x
  have hh := congrArg (fun q : G.Walk r r => x∈q.support) (p.take_spec hv)
  simp only [Walk.mem_support_append_iff] at hh
  simp only [insertBacktrack,Walk.mem_support_append_iff,SimpleGraph.Adj.support_toWalk]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  have hxv : x=v → x∈(p.takeUntil v hv).support := fun he => he.symm ▸ (p.takeUntil v hv).end_mem_support
  have hiff := eq_iff_iff.mp hh
  tauto

end WP.V5.CoefficientsVolume.GraphCycleLowCount
