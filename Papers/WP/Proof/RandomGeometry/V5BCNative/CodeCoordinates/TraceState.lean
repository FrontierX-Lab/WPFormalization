import Papers.WP.Proof.RandomGeometry.V5BCNative.CodeCoordinates.AngleTree

/-! The existing literal trace state is the disjoint union of an actual
finite angle tree and a spine index. No stochastic state is added. -/
noncomputable section
namespace WP.V5.Brownian.BC.CodeCoordinates
open MeasureTheory WP.V5.Brownian.BC.Geometry Common

def traceStateEquiv : TraceState ≃ AngleTree ⊕ ℕ where
  toFun q := match q with | .finite t => .inl t | .spine k => .inr k
  invFun q := match q with | .inl t => .finite t | .inr k => .spine k
  left_inv q := by cases q <;> rfl
  right_inv q := by cases q <;> rfl

instance traceStateMeasurableSpace : MeasurableSpace TraceState :=
  MeasurableSpace.comap traceStateEquiv inferInstance

def traceStateMeasurableEquiv : TraceState ≃ᵐ AngleTree ⊕ ℕ where
  toEquiv := traceStateEquiv
  measurable_toFun := comap_measurable _
  measurable_invFun := by
    rw [measurable_comap_iff]
    change Measurable (fun q : AngleTree ⊕ ℕ => traceStateEquiv (traceStateEquiv.symm q))
    have he : (fun q : AngleTree ⊕ ℕ => traceStateEquiv (traceStateEquiv.symm q)) = id := by
      funext q
      exact traceStateEquiv.apply_symm_apply q
    rw [he]
    exact measurable_id

@[fun_prop] theorem measurable_stateFinite : Measurable TraceState.finite := by
  rw [measurable_comap_iff]
  exact measurable_inl

@[fun_prop] theorem measurable_stateSpine : Measurable TraceState.spine := by
  rw [measurable_comap_iff]
  exact measurable_inr

theorem measurable_prod_traceState {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A × TraceState → B)
    (hf : Measurable (fun q : A × AngleTree => f (q.1,.finite q.2)))
    (hs : Measurable (fun q : A × ℕ => f (q.1,.spine q.2))) : Measurable f := by
  apply ((MeasurableEquiv.refl A).prodCongr traceStateMeasurableEquiv.symm).measurable_comp_iff.mp
  exact measurable_prod_sum _ hf hs

end WP.V5.Brownian.BC.CodeCoordinates
