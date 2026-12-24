import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanEndAbelian

/-! An integral boundary relation is realized by an actual list of paired sides. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function Topology Filter
open scoped UpperHalfPlane MatrixGroups unitInterval
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.MarkedReference
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel
open WP.Topology.FreePuncturedWinding
local notation "SL₂" => SL(2, ℝ)

open scoped commutatorElement
variable {G : Type} [Group G]

omit [Group G] in
theorem pair_shuffle (s t u v : List G) :
    ((s ++ t) ++ (u ++ v)).Perm ((s ++ u) ++ (t ++ v)) := by
  have h := ((List.perm_append_comm (l₁ := t) (l₂ := u)).append_right v).append_left s
  simpa only [List.append_assoc] using h

theorem commutator_sides {x : G} (h : Abelianization.of x = 1) :
    ∃ s t : List G, s.prod = x ∧ s.Perm (t ++ t.map Inv.inv) := by
  have hc : x ∈ (Abelianization.of (G := G)).ker := h
  rw [Abelianization.ker_of,commutator_eq_closure] at hc
  clear h
  induction hc using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b,c,rfl⟩ := mem_commutatorSet_iff.mp ha
    exact ⟨[b,c,b⁻¹,c⁻¹],[b,c],by simp [commutatorElement_def,mul_assoc],List.Perm.refl _⟩
  | one => exact ⟨[],[],rfl,List.Perm.refl _⟩
  | mul a b _ _ ia ib =>
    obtain ⟨s,t,rfl,hs⟩ := ia
    obtain ⟨u,v,rfl,hu⟩ := ib
    refine ⟨s ++ u,t ++ v,List.prod_append,?_⟩
    rw [List.map_append]
    exact (hs.append hu).trans (pair_shuffle _ _ _ _)
  | inv a _ ih =>
    obtain ⟨s,t,rfl,hs⟩ := ih
    refine ⟨(s.map Inv.inv).reverse,t,(List.prod_inv_reverse s).symm,?_⟩
    refine (List.reverse_perm _).trans ((hs.map Inv.inv).trans ?_)
    simpa using (List.perm_append_comm (l₁ := t.map Inv.inv) (l₂ := t))

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Physical.Holonomy.Goldman.Periods
