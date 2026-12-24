import Papers.WP.Proof.AlgebraicGeometry.ActualComplexAffineEtaleLift

/-! Real smooth complex-point charts from integral regular coordinates
on finite-type affine schemes, and their local étale comparisons. -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {S T : Scheme.{0}}


local notation "ground" => Spec (CommRingCat.of ℂ)

theorem exists_gens [IsAffine S] (p : S ⟶ ground) [LocallyOfFiniteType p] :
    ∃ t : Finset Γ(S, ⊤),
      Subring.closure (Set.range (complexGroundScalar p) ∪ (t : Set Γ(S, ⊤))) = ⊤ := by
  let _ := (complexGroundScalar p).toAlgebra
  have h : Algebra.FiniteType ℂ Γ(S, ⊤) :=
    RingHom.FiniteType.comp (HasRingHomProperty.appTop (P := @LocallyOfFiniteType) p
      inferInstance)
      (RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).surjective)
  obtain ⟨t, ht⟩ := h.1
  refine ⟨t, ?_⟩
  change Subring.closure (Set.range (algebraMap ℂ Γ(S, ⊤)) ∪ (t : Set Γ(S, ⊤))) = ⊤
  rw [← Algebra.adjoin_eq_ring_closure, ht]
  rfl

theorem AnalyticPoints.comp {a : E → Point T} {x : E} (ha : AnalyticPoints a x)
    (f : T ⟶ S) : AnalyticPoints (fun z => a z ≫ f) x := by
  unfold AnalyticPoints RegularNear at *
  filter_upwards [ha] with y hy
  intro r
  simp only [← eval_comp, RingHom.comp_apply]
  exact hy _

variable [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]

def chart [IsAffine S] (p : S ⟶ ground) [LocallyOfFiniteType p]
    (a : E → Point S) {U : Set E} (hU : IsOpen U) (ha : ∀ y ∈ U, AnalyticPoints a y)
    (hp : ∀ y ∈ U, a y ≫ p = 𝟙 _) : ComplexPointChart p U where
  point y := a y
  overBase y := hp y y.property
  gens := (exists_gens p).choose
  generate := (exists_gens p).choose_spec
  smooth r _ y hy := by
    have h : AnalyticAt ℂ (fun z => complexPointEval (a z) r) y :=
      (show RegularNear _ y from ha y hy).self_of_nhds r
    have h' : AnalyticAt ℝ (fun z => complexPointEval (a z) r) y := h.restrictScalars
    apply (ContDiffAt.contDiffWithinAt (n := ∞) _)
    apply h'.contDiffAt.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hy] with z hz
    exact complexRegularValue_on _ _ hz

theorem chart_lift [CompleteSpace E] [IsAffine S] [IsAffine T] (f : T ⟶ S)
    [Etale f] (p : S ⟶ ground) [LocallyOfFiniteType p] {a : E → Point S} {x : E}
    (ha : AnalyticPoints a x) (hp : ∀ᶠ z in 𝓝 x, a z ≫ p = 𝟙 _)
    {t : Point T} (ht : t ≫ f = a x) :
    ∃ (U : Set E) (_ : IsOpen U) (hx : x ∈ U) (C : ComplexPointChart (f ≫ p) U),
      C.point ⟨x, hx⟩ = t ∧ (∀ z : U, C.point z ≫ f = a z) ∧
      ∀ r, AnalyticOnNhd ℂ (complexRegularValue C.point r) U := by
  obtain ⟨b, hb⟩ := affine_lift f ha ht
  have hy : ∀ᶠ y in 𝓝 x, AnalyticPoints b y :=
    eventually_eventually_nhds.mpr hb.analytic
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp ((hy.and hp).and hb.projects)
  have H (z : E) (hz : z ∈ U) : b z ≫ f ≫ p = 𝟙 _ := by
    rw [← Category.assoc, (hu hz).2, (hu hz).1.2]
  let C := chart (f ≫ p) b ho (fun _ hz => (hu hz).1.1) H
  refine ⟨U, ho, hx, C, hb.at_center, fun z => (hu z.property).2, ?_⟩
  intro r z hz
  have A : AnalyticAt ℂ (fun y => complexPointEval (b y) r) z :=
    (show RegularNear _ z from (hu hz).1.1).self_of_nhds r
  apply A.congr
  filter_upwards [ho.mem_nhds hz] with y hy'
  exact (complexRegularValue_on C.point r hy').symm

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale
