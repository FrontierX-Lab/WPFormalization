import Papers.WP.Proof.AlgebraicGeometry.ActualComplexDeligneFlatSites

/-! The property of a flat logarithmic norm is open and is constant on marked orbits. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces

open Moving.FibreIntegral.Relative

variable {g n d : ℕ} {ι : Type} {Y : ι → Family g n}
    {P : Pieces Y d} {R : P.Pairs} {i j : Index Y} {x y : Model d}
    [∀ i, LocallyOfFiniteType (Y i).ground] {l : Fin n}
    (m : Hermitian.Metric (line R l)) (u : Cutoff P)

namespace LogCorrection

theorem FlatNear.open_near (h : FlatNear m i x) :
    ∀ᶠ w in 𝓝 x, FlatNear m i w := by
    unfold FlatNear at *
    exact h.eventually_nhds

theorem FlatNear.along (hx : x ∈ (P i).coordinates.domain)
    (hy : y ∈ (P j).coordinates.domain) (e : P.curve i x ⟶ P.curve j y)
    (h : FlatNear m j y) : FlatNear m i x := by
  obtain ⟨a,rfl,rfl,ha,rfl⟩ := (overlap_iff R hx hy).mp ⟨e⟩
  let f := a.branch.change
  have ht : Tendsto f (𝓝 x) (𝓝 (f x)) := (a.branch.analytic _ ha).continuousAt.tendsto
  filter_upwards [ht.eventually h, f.open_source.eventually_mem ha] with t he ht'
  intro z b hb hz
  subst t
  let v := fun w => factor R a.i a.j l (a.branch.point (b w))
  have hv : AnalyticAt ℂ v z :=
    ((show RegularNear _ (b z) from a.branch.regular _ ht').self_of_nhds
      (coeff R a.i a.j l).val).comp hb
  apply (he z (f ∘ b) ((a.branch.analytic _ ht').comp hb) rfl).with_unit hv
    (factor_nonzero R a.i a.j l _)
  filter_upwards [hb.continuousAt.eventually (f.open_source.eventually_mem ht')] with w hw
  have he' := log_change m (a.branch.source hw) (a.branch.target (f.map_source hw))
    (a.branch.left _ hw) (a.branch.right _ hw)
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + _) he'.symm)

include m in
theorem flat_orbits (V : Finset (Site P)) :
    ∃ m' : Hermitian.Metric (line R l), ∀ s ∈ V, ∀ i x,
      x ∈ (P i).coordinates.domain → Nonempty (P.curve i x ⟶ P.curve s.chart s.coord) →
      FlatNear m' i x := by
  obtain ⟨m',hm⟩ := flat_sites m V
  exact ⟨m',fun s hs _ _ hx he => (hm s hs).along m' hx s.inside he.some⟩

end LogCorrection

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Pieces
