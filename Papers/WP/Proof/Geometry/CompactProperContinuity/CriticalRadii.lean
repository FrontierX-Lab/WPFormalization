import Papers.WP.Proof.Geometry.MeasuredTopologyDefinitions
import Mathlib.Topology.Order.LocalExtr
import Mathlib.Topology.Bases

/-! The exceptional geometric radii are actual local-minimum VALUES, not
measure atoms. These values are countable by a genuine countable-basis proof. -/
noncomputable section
set_option autoImplicit false
open Set Metric Filter Topology
namespace WP.V5.MeasuredGeometry.CompactGlobal

variable {A : Type*} [TopologicalSpace A] [SecondCountableTopology A]

def localMinimumValues (f : A → ℝ) : Set ℝ :=
  {r | ∃ x, IsLocalMin f x ∧ f x=r}

theorem localMinimumValues_countable (f : A → ℝ) :
    (localMinimumValues f).Countable := by
  apply ((TopologicalSpace.countable_countableBasis A).image
    (fun U : Set A => sInf (f '' U))).mono
  rintro r ⟨x,hx,rfl⟩
  have hn : {y | f x ≤ f y} ∈ 𝓝 x := hx
  obtain ⟨U,hU,hxU,hUf⟩ := (TopologicalSpace.isBasis_countableBasis A).mem_nhds_iff.mp hn
  refine ⟨U,hU,?_⟩
  have hlo : ∀ y ∈ f '' U, f x ≤ y := by
    rintro y ⟨a,ha,rfl⟩
    exact hUf ha
  have hmem : f x ∈ f '' U := ⟨x,hxU,rfl⟩
  exact le_antisymm (csInf_le ⟨f x,hlo⟩ hmem) (le_csInf ⟨f x,hmem⟩ hlo)

variable {X : Type*} [MetricSpace X] [SecondCountableTopology X]

omit [SecondCountableTopology X] in
theorem closedBall_subset_closure_ball_of_not_localMinimumValue
    (o : X) (r : ℝ) (hr : r ∉ localMinimumValues (fun x : X => dist x o)) :
    closedBall o r ⊆ closure (ball o r) := by
  intro x hx
  by_contra hn
  have hxEq : dist x o=r := by
    apply le_antisymm hx
    by_contra hlt
    exact hn (subset_closure (show x ∈ ball o r from lt_of_not_ge hlt))
  have hmin : IsLocalMin (fun x : X => dist x o) x := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with y hy
    have hy' : ¬dist y o < r := fun h => hy (subset_closure h)
    exact hxEq ▸ le_of_not_gt hy'
  exact hr ⟨x,hmin,hxEq⟩

theorem closure_ball_eq_closedBall_except_countable (o : X) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ r ∉ E, closure (ball o r)=closedBall o r := by
  refine ⟨localMinimumValues (fun x : X => dist x o),localMinimumValues_countable _,?_⟩
  intro r hr
  exact le_antisymm closure_ball_subset_closedBall
    (closedBall_subset_closure_ball_of_not_localMinimumValue o r hr)

end WP.V5.MeasuredGeometry.CompactGlobal
