import Papers.WP.Proof.Geometry.ActualPhysicalEdgeSides.SideBoxes

noncomputable section
set_option autoImplicit false
universe u
open Set Topology Filter
namespace WP.V5.Stage1.PhysicalSides

/-- A label chosen from the unique ACTUAL side component. The input is
used only in this generic choice lemma; the actual source discharges it
from the proved single-line neighborhood and tube coordinates. -/
def sideLabel {X:Type u} [TopologicalSpace X] (F:ℝ×ℝ→X) (G:Set X) (I:Set ℝ)
    (h:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c)
    (b:Bool) (t:I) :ConnectedComponents {x:X //x∉G}:=(h t.val t.property b).choose

theorem sideLabel_spec {X:Type u} [TopologicalSpace X] (F:ℝ×ℝ→X) (G:Set X) (I:Set ℝ)
    (h:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c)
    (b:Bool) (t:I) :SideAdjoins F G t.val b (sideLabel F G I h b t):=(h t.val t.property b).choose_spec.1

/-- Actual side labels are locally constant in the ORIGINAL real edge
parameter, not in a replacement boundary circle. -/
theorem sideLabel_locally_constant {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (I:Set ℝ)
    (h:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c)
    (b:Bool) :IsLocallyConstant (sideLabel F G I h b):=by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro t
  have hh:=sideAdjoins_eventually F G t.val b (sideLabel F G I h b t) (sideLabel_spec F G I h b t)
  have hp:=continuous_subtype_val.continuousAt.preimage_mem_nhds hh
  filter_upwards [hp] with u hu
  exact sideAdjoins_unique F G u.val b _ _ (sideLabel_spec F G I h b u) hu

/-- A geometric side belongs to one and the same actual component along
the ENTIRE original open interval. Both flags remain, even when their
component labels happen to coincide. -/
theorem sideLabel_constant {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (I:Set ℝ) (hI:IsPreconnected I)
    (h:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c)
    (b:Bool) (t u:I) :sideLabel F G I h b t=sideLabel F G I h b u:=by
  let _ :PreconnectedSpace I:=isPreconnected_iff_preconnectedSpace.mp hI
  exact (sideLabel_locally_constant F G I h b).apply_eq_of_preconnectedSpace t u

/-- Exact finite two-flag accounting: every actual side incidence along
an edge is one of these TWO labelled occurrences. The labels need not be
injective; two sides of a nonseparating edge are not discarded. -/
theorem two_side_component_labels {X:Type u} [TopologicalSpace X]
    (F:ℝ×ℝ→X) (G:Set X) (I:Set ℝ) (hI:IsPreconnected I)
    (h:∀t∈I,∀b:Bool,∃!c:ConnectedComponents {x:X //x∉G},SideAdjoins F G t b c)
    (t0:I) :
    ∃L:Bool→ConnectedComponents {x:X //x∉G},
      (∀t:I,∀b:Bool,SideAdjoins F G t.val b (L b)) ∧
      (∀t:I,∀b:Bool,∀c,SideAdjoins F G t.val b c → c=L b):=by
  refine ⟨fun b=>sideLabel F G I h b t0,?_,?_⟩
  · intro t b
    change SideAdjoins F G t.val b (sideLabel F G I h b t0)
    rw [←sideLabel_constant F G I hI h b t t0]
    exact sideLabel_spec F G I h b t
  · intro t b c hc
    exact (sideAdjoins_unique F G t.val b _ _ hc (sideLabel_spec F G I h b t)).trans
      (sideLabel_constant F G I hI h b t t0)

end WP.V5.Stage1.PhysicalSides
