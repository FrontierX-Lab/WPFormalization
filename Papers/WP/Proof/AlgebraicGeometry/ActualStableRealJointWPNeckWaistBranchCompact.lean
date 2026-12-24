import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPNeckWaistTubeClosed

/-! Local tests for logarithms along a transverse waist orbit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Metric
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
section
variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z] [T2Space Z]
  {L : Set X} {f : X → Z}

theorem compact_branches (hc : IsCompact L) (hf : ∀ x ∈ L, ContinuousAt f x)
    (y : Z) (hi : ∀ x ∈ L, f x = y → ∀ᶠ z in 𝓝 x, f z = y → z = x) :
    {x | x ∈ L ∧ f x = y}.Finite := by
  let P := fun T : Set X => {x | x ∈ T ∧ f x = y}.Finite
  apply hc.induction_on (p := P)
  · exact Set.finite_empty.subset (fun _ hx => hx.1)
  · exact fun _ _ h h' => h'.subset (fun _ hx => ⟨h hx.1, hx.2⟩)
  · intro A B hA hB
    refine (hA.union hB).subset ?_
    rintro x ⟨h, hx⟩
    exact h.imp (fun ha => ⟨ha, hx⟩) fun hb => ⟨hb, hx⟩
  intro x hx
  by_cases h : f x = y
  · refine ⟨_, mem_nhdsWithin_of_mem_nhds (hi x hx h), ?_⟩
    exact (Set.finite_singleton x).subset fun _ hz => hz.1 hz.2
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hf x hx).eventually_ne h), ?_⟩
  exact Set.finite_empty.subset fun _ hz => (hz.1 hz.2).elim

theorem compact_near_branches (hc : IsCompact L) (hf : ∀ x ∈ L, ContinuousAt f x)
    (y : Z) (P : X → Prop) (hp : ∀ x ∈ L, f x = y → ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ L, f x = z → P x := by
  let Q := fun T : Set X => ∀ᶠ z in 𝓝 y, ∀ x ∈ T, f x = z → P x
  apply hc.induction_on (p := Q)
  · exact Eventually.of_forall fun _ _ h => (notMem_empty _ h).elim
  · exact fun _ _ h h' => h'.mono fun _ hz x hx => hz x (h hx)
  · intro A B hA hB
    filter_upwards [hA, hB] with z ha hb x hx
    exact hx.elim (ha x) (hb x)
  intro x hx
  by_cases h : f x = y
  · refine ⟨_, mem_nhdsWithin_of_mem_nhds (hp x hx h), ?_⟩
    exact Eventually.of_forall fun _ _ hz _ => hz
  obtain ⟨U, V, hU, hV, hUV₁, hUV₂, hUV⟩ := t2_separation h
  refine ⟨_, mem_nhdsWithin_of_mem_nhds ((hf x hx) (hU.mem_nhds hUV₁)), ?_⟩
  filter_upwards [hV.mem_nhds hUV₂] with z hz v hv he
  exact (Set.disjoint_left.mp hUV hv (he.symm ▸ hz)).elim
end

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Drop.Cycles
