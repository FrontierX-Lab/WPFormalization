import Papers.WP.Proof.Local.SourceExcessTypeVanishing.Marginal
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.CuspFirst

/-! A genuine stable two-vertex descriptor with ALL k physical root slots.
The exterior has genus 3, with no original cusp labels reassigned. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.ExcessTypes
open WP.External WP.V5.Local.CutSlot WP.V5.Stage1.CutBoundary

abbrev parallelCut (a k:ℕ):MulticurveCutData a k where
 components:=2
 genus c:=if c=0 then 0 else 3
 cuspVertex _:=0
 edgeVertex q:=q.2

def parallelLab (a k:ℕ)(c:Fin 2):Fin k≃CarrierSide (parallelCut a k) c where
 toFun i:=⟨(i,c),rfl⟩
 invFun q:=q.val.1
 left_inv _:=rfl
 right_inv q:=by
  apply Subtype.ext
  change (q.val.1,c)=q.val
  exact Prod.ext rfl q.property.symm

@[simp] theorem parallelLab_edge (a k:ℕ)(c:Fin 2)(i:Fin k):
 edgeOf (parallelCut a k) c (parallelLab a k c) i=i:=rfl

@[simp] theorem parallel_cusp_root (a k:ℕ):cuspCount (parallelCut a k) 0=a:=by
 simp [cuspCount,parallelCut]

@[simp] theorem parallel_cusp_outer (a k:ℕ):cuspCount (parallelCut a k) 1=0:=by
 simp [cuspCount,parallelCut]

@[simp] theorem parallel_boundary_root (a k:ℕ):(parallelCut a k).boundaryCount 0=a+k:=by
 simpa only [parallel_cusp_root] using carrier_boundaryCount (parallelCut a k) 0 (parallelLab a k 0)

@[simp] theorem parallel_boundary_outer (a k:ℕ):(parallelCut a k).boundaryCount 1=k:=by
 simpa only [parallel_cusp_outer,zero_add] using carrier_boundaryCount (parallelCut a k) 1 (parallelLab a k 1)

theorem parallel_stable (a k:ℕ)(st:WP.Stable 0 (a+k)):
 ∀c,WP.Stable ((parallelCut a k).genus c) ((parallelCut a k).boundaryCount c):=by
 intro c
 fin_cases c
 · change WP.Stable 0 ((parallelCut a k).boundaryCount (0:Fin 2))
   rw [parallel_boundary_root]
   exact st
 · change WP.Stable 3 ((parallelCut a k).boundaryCount (1:Fin 2))
   rw [parallel_boundary_outer]
   unfold WP.Stable
   omega

theorem parallel_connected (a k:ℕ)(hk:0<k):
 (parallelCut a k).ConnectedWithin Finset.univ:=by
 refine ⟨Finset.univ_nonempty,?_⟩
 intro c _ d _
 by_cases h:c=d
 · subst d;exact Relation.ReflTransGen.refl
 · apply Relation.ReflTransGen.single
   refine ⟨Finset.mem_univ _,Finset.mem_univ _,⟨0,hk⟩,?_⟩
   fin_cases c <;> fin_cases d <;> simp_all [parallelCut]

theorem parallel_euler (a k:ℕ)(_hk:0<k):
 (∑c,(parallelCut a k).genus c)+k+1=(k+2)+(parallelCut a k).components:=by
 simp [parallelCut,Fin.sum_univ_two]
 omega

theorem parallel_parent_stable (a k:ℕ):WP.Stable (k+2) a:=by
 unfold WP.Stable
 omega

end WP.V5.ExcessTypes
