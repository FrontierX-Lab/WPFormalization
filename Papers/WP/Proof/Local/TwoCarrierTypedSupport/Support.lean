import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
noncomputable section
set_option autoImplicit false
open scoped Classical ENNReal BigOperators
namespace WP.V5.Stage1.PairTypedSupport

/-- Restrict a genuine nonzero-support bijection by a preserved actual
predicate. Zero values and arbitrary NN sizes are retained exactly. -/
theorem filtered_support_equiv_tsum {A B:Type*}(u:A→ℝ≥0∞)(v:B→ℝ≥0∞)
    (e:Function.support u≃Function.support v)(he:∀x,u x.val=v (e x).val)
    (P:A→Prop)(Q:B→Prop)(hP:∀x,P x.val↔Q (e x).val):
    (∑'x,if P x then u x else 0)=∑'y,if Q y then v y else 0:=by
  have hu:Function.support (fun x=>if P x then u x else 0)⊆Function.support u:=by
    intro x hx
    by_contra hn
    have hz:u x=0:=by simpa only [Function.mem_support,not_not] using hn
    exact hx (by simp only [hz,ite_self])
  have hv:Function.support (fun y=>if Q y then v y else 0)⊆Function.support v:=by
    intro y hy
    by_contra hn
    have hz:v y=0:=by simpa only [Function.mem_support,not_not] using hn
    exact hy (by simp only [hz,ite_self])
  calc
    _=∑'x:Function.support u,if P x.val then u x.val else 0:=
      (tsum_subtype_eq_of_support_subset hu).symm
    _=∑'x:Function.support u,if Q (e x).val then v (e x).val else 0:=by
      apply tsum_congr
      intro x
      rw [←hP x,←he x]
    _=∑'y:Function.support v,if Q y.val then v y.val else 0:=
      e.tsum_eq (fun y=>if Q y.val then v y.val else 0)
    _=_:=tsum_subtype_eq_of_support_subset hv

end WP.V5.Stage1.PairTypedSupport
