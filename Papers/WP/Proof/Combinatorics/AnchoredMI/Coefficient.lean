import Papers.WP.Proof.Combinatorics.AnchoredLeading.Source
import Papers.WP.Proof.Combinatorics.TreeSides.CutSides
import Papers.WP.Proof.RandomGeometry.V5Dense.RootedCutCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.AnchoredMI
open WP.External WP.Critical WP.V5.Stage1.AnchoredLeading
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (a : Fin q → ℕ)

/-- The named parent-genus root is a TRUE actual component of the original
cut, via its actual genus-anchored realization, not an area-only inference. -/
theorem actual_parent_genus_root (root : Fin q) (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    ∃ v : Fin (T.cut o.val).components, (T.cut o.val).genus v=g ∧
      ∀ c, c≠v → (T.cut o.val).genus c=0 := by
  let R := anchoredRealization T S a o
  refine ⟨R.vertices.symm root,?_,?_⟩
  · have he := congrFun (anchoredRealization_genus T S a o) root
    change (T.cut o.val).genus (R.vertices.symm root)=a root at he
    exact he.trans hroot
  · intro c hc
    have hne : R.vertices c≠root := by
      intro he
      apply hc
      exact (R.vertices.symm_apply_apply c).symm.trans (congrArg R.vertices.symm he)
    have he := congrFun (anchoredRealization_genus T S a o) (R.vertices c)
    change (T.cut o.val).genus (R.vertices.symm (R.vertices c))=a (R.vertices c) at he
    simpa only [R.vertices.symm_apply_apply,hz _ hne] using he

/-- Actual genus/Euler imply a TRUE original labelled tree; every original
edge has an IsSide supplied by the unique existing TreeSides owner. -/
theorem actual_original_sides (root : Fin q) (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    ∀ e : Fin r, ∃ U : Finset (Fin (T.cut o.val).components), (T.cut o.val).IsSide e U := by
  obtain ⟨v,hv,hzero⟩ := actual_parent_genus_root T S a root hroot hz o
  have hsum : (∑ c, (T.cut o.val).genus c)=g := by
    rw [Finset.sum_eq_single v]
    · exact hv
    · intro c _ hc
      exact hzero c hc
    · intro hc
      exact False.elim (hc (Finset.mem_univ v))
  have hcomp : (T.cut o.val).components=r+1 := by
    have he := T.cut_euler o.val
    rw [hsum] at he
    omega
  exact fun e => ⟨_,WP.V5.Stage1.TreeSides.original_edge_side (T.cut o.val) (T.cut_connected o.val) hcomp e⟩

/-- The true orientation stabilizer index is one, from the actual original
labelled tree and its positive parent-genus root. This is independent of the
one-handle count and of the MI normalization. -/
theorem actual_anchored_orientation_index_one (root : Fin q) (hg : 2 ≤ g)
    (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (o : AnchoredOrbits T S a (g:=g) (n:=n)) :
    (T.cut o.val).orientationStabilizerIndex=1 := by
  obtain ⟨v,hv,hzero⟩ := actual_parent_genus_root T S a root hroot hz o
  have hcuts := actual_original_sides T S a root hroot hz o
  exact WP.V5.DenseAllrCutCoefficient.rooted_orientation_index_one (T.cut o.val)
    (T.cut_connected o.val) hcuts v (by omega) hv hzero

/-- Exact full-orbifold SOURCE coefficient on actual leading anchored
classes. The full G volumes already include the one-handle half. -/
theorem actual_anchored_coefficient_one (root : Fin q) (hg : 2 ≤ g)
    (hroot : a root=g) (hz : ∀ c, c≠root → a c=0)
    (o : AnchoredOrbits T S a (g:=g) (n:=n)) : T.coefficient o.val=1 := by
  have hor := actual_anchored_orientation_index_one T S a root hg hroot hz o
  simp only [MulticurveTopology.coefficient,hor,Nat.cast_one,inv_one]

end WP.V5.Stage1.AnchoredMI
