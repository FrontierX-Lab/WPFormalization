import Papers.WP.Proof.Local.ActualAnnularSimpleMean.Source
import Papers.WP.Proof.External.ShortFillingGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
universe u v w z
open Set Filter MeasureTheory
open scoped Classical BigOperators Topology UpperHalfPlane MatrixGroups ENNReal
namespace WP.V5.Local.AnnularVariance
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.AnnularMean WP.V5.Stage1.SimpleFirstMean
open WP.V5.Local WP.V5.Local.TupleIntegral WP.V5.Local.AnnularBorel
open WP.V5.Stage1.AnnularBound WP.V5.Stage1.CyclicModels WP.V5.Stage1.PositiveTupleSplit
variable {P:WP.PsiTheory}{G:WeilPeterssonGeometry.{u,v} P}
 {H:HyperbolicCurveGeometry.{u,v,w} G}(A:AmbientRealization H)
 (T:MulticurveTopology.{u,v,w,z} G H)(AC:AmbientCurveCompatibility A T)

include AC in
/-- Pointwise SAME-X equality, not merely equality of WP first means.
The ordinary primitive equivalence preserves the actual simple predicate and
physical length. No curve selection or new statistical premise occurs. -/
theorem actual_simple_sum_eq {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    {M:Type*}[AddCommMonoid M](R:ℝ)(q:ℝ→M):
    actualSimpleSum (A.model g n X) R q=simpleSum H X R q:=by
  symm
  unfold actualSimpleSum actualSimpleFamily simpleSum shortSimpleFamily
  apply Finset.sum_bij (fun gamma _=>A.primitiveEquiv g n X gamma)
  · intro gamma hgamma
    obtain ⟨hshort,hsimple⟩:=Finset.mem_filter.mp hgamma
    apply Finset.mem_filter.mpr
    constructor
    · apply ((A.model g n X).curves.mem_short R _).mpr
      change (A.model g n X).curves.length (A.primitiveEquiv g n X gamma)≤R
      rw [A.length_eq]
      exact (H.mem_shortPrimitive X R _).mp hshort
    · exact (AC.simple_iff g n X gamma).mp hsimple
  · intro a _ b _ hab
    exact (A.primitiveEquiv g n X).injective hab
  · intro gamma hgamma
    let e:=A.primitiveEquiv g n X
    refine ⟨e.symm gamma,?_,e.apply_symm_apply gamma⟩
    obtain ⟨hshort,hsimple⟩:=Finset.mem_filter.mp hgamma
    apply Finset.mem_filter.mpr
    constructor
    · apply (H.mem_shortPrimitive X R _).mpr
      rw [←A.length_eq]
      change (A.model g n X).curves.length (e (e.symm gamma))≤R
      rw [e.apply_symm_apply]
      exact ((A.model g n X).curves.mem_short R _).mp hshort
    · apply (AC.simple_iff g n X (e.symm gamma)).mpr
      change SimpleTrace (A.model g n X) (e (e.symm gamma))
      rwa [e.apply_symm_apply]
  · intro gamma _
    rw [A.length_eq]

include AC in
/-- The literal source's complete unoriented annular sum equals the same
old complete simple catalogue POINTWISE; inverse orientations are inside U. -/
theorem source_annular_sum_eq_old {g n:ℕ}(X:G.Moduli g n (fun _=>0))
    (R:ℝ)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ):
    (∑'gamma:SimpleCurve (A.model g n X),
      hyperbolicSignedFibre ((A.model g n X).curves.length gamma.val)
        ((A.model g n X).curves.representative gamma.val).period_pos
        R j (extendWindowTest f))=simpleSum H X R (annularWeight R j f):=by
  rw [source_annular_sum_eq _ R j hj f,actual_simple_sum_eq A T AC]

/-- The bound for the actual cyclic fibre is uniform over all positive
orders and all bounded Borel tests at a fixed displacement radius. -/
theorem actual_annular_weight_uniform_bound (R : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (j : ℕ) (_hj : 0 < j) (f : WindowTuple R j → ℝ)
      (_hf : Measurable f) (C : ℝ), (∀ a, |f a| ≤ C) →
        ∀ L : ℝ, |annularWeight R j f L| ≤ K * max C 0 := by
  obtain ⟨K,hK,hBounds⟩ := uniform_small_order_window_fibres R
  refine ⟨K,hK,?_⟩
  intro j hj f hf C hC L
  by_cases hL : 0 < L
  · rw [annularWeight_pos R j f L hL]
    by_cases hSmall : j ≤ 2
    · have hc : j = 1 ∨ j = 2 := by omega
      exact (hBounds L hL j hc f hf C hC).2
    · rw [(window_fibres_vanish_above_two L hL R j (by omega) f).2,abs_zero]
      positivity
  · rw [annularWeight_nonpos R j f L (le_of_not_gt hL),abs_zero]
    positivity

/-- The actual cyclic U weight is bounded on all physical lengths for any
bounded Borel window test. -/
theorem actual_annular_weight_bounded (R:ℝ)(j:ℕ)(hj:0<j)(f:WindowTuple R j→ℝ)
    (hf:Measurable f)(C:ℝ)(hC:∀a,|f a|≤C):
    ∃K:ℝ,0≤K ∧ Measurable (annularWeight R j f) ∧∀L:ℝ,|annularWeight R j f L|≤K:=by
  obtain ⟨K,hK,hBound⟩ := actual_annular_weight_uniform_bound R
  exact ⟨K*max C 0,mul_nonneg hK.le (le_max_right _ _),
    measurable_annularWeight R j hj f hf C hC,hBound j hj f hf C hC⟩

end WP.V5.Local.AnnularVariance
