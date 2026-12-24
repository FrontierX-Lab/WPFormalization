import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.DipoleReindex
import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.Unordered

noncomputable section
set_option autoImplicit false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal
namespace WP.V5.CompetingCuts
open WP.External WP.Critical

/-- The literal total length test, with no artificial fixed number of cuts. -/
def sumLengthTest (r : ℕ) (L : ℝ) (x : Fin r → ℝ) : ℝ≥0∞ :=
  if (∑ i,x i) ≤ L then 1 else 0

lemma sumLengthTest_measurable (r : ℕ) (L : ℝ) : Measurable (sumLengthTest r L) := by
  apply Measurable.ite _ measurable_const measurable_const
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

/-- The actual tuple family of a SINGLE genuine full cut orbit. -/
def orbitLengthPredicate {g n r : ℕ} (o : T.Orbit g n r) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) (f : Fin r → H.Primitive g n X) : Prop :=
  T.orbitMem o X f ∧ (∑ i,H.length (f i)) ≤ L

/-- Physical sets of actual geodesics, with existential ordering counted once. -/
def unorderedOrbitCount {g n r : ℕ} (o : T.Orbit g n r) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' _s : UnorderedWitness (orbitLengthPredicate T o L X), 1

lemma orderedOrbitCount_eq_orbitSum {g n r : ℕ} (o : T.Orbit g n r)
    (L : ℝ) (X : G.Moduli g n (fun _ => 0)) :
    (∑' _f : {f : Fin r → H.Primitive g n X // orbitLengthPredicate T o L X f}, (1:ℝ≥0∞))=
      T.orbitSum o (sumLengthTest r L) X := by
  let p := fun f : Fin r → H.Primitive g n X => T.orbitMem o X f
  let q := fun f : Fin r → H.Primitive g n X => (∑ i,H.length (f i)) ≤ L
  let e := Equiv.subtypeSubtypeEquivSubtypeInter p q
  have he := e.tsum_eq (fun _ => (1:ℝ≥0∞))
  have hs := tsum_subtype {f : Subtype p | q f.val} (fun _ => (1:ℝ≥0∞))
  calc
    _ = ∑' _f : {f : Subtype p // q f.val}, (1:ℝ≥0∞) := he.symm
    _ = ∑' f : Subtype p, ({f : Subtype p | q f.val}).indicator (fun _ => (1:ℝ≥0∞)) f := hs
    _ = _ := by
      apply tsum_congr
      intro f
      simp only [Set.indicator_apply,Set.mem_ofPred_eq,sumLengthTest,
        q]

/-- Exact r! physical reordering domination for a genuine two-side cut.
The reciprocal factorial comes from actual orderings, NOT the original
orientation-only Mirzakhani coefficient. -/
theorem unorderedOrbitCount_le_ordered_factorial
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    (o : T.Orbit g n r) (hD : TwoSide (T.cut o)) (L : ℝ)
    (X : G.Moduli g n (fun _ => 0)) :
    unorderedOrbitCount T o L X ≤
      (r.factorial:ℝ≥0∞)⁻¹*T.orbitSum o (sumLengthTest r L) X := by
  have hi (f : Fin r → H.Primitive g n X) (hf : orbitLengthPredicate T o L X f) :
      Function.Injective f := T.orbit_injective o X f hf.1
  have hp (f : Fin r → H.Primitive g n X) (hf : orbitLengthPredicate T o L X f)
      (e : Equiv.Perm (Fin r)) : orbitLengthPredicate T o L X (fun i => f (e i)) := by
    refine ⟨twoSide_orbitMem_permutation T RG o hD X f hf.1 e,?_⟩
    exact (Equiv.sum_comp e (fun i => H.length (f i))).trans_le hf.2
  exact (unordered_count_le_factorial_inverse (orbitLengthPredicate T o L X) hi hp).trans_eq
    (congrArg (fun a : ℝ≥0∞ => (r.factorial:ℝ≥0∞)⁻¹*a)
      (orderedOrbitCount_eq_orbitSum T o L X))

lemma one_le_unorderedOrbitCount_of_exists {g n r : ℕ} (o : T.Orbit g n r)
    (L : ℝ) (X : G.Moduli g n (fun _ => 0))
    (hf : ∃ f : Fin r → H.Primitive g n X, orbitLengthPredicate T o L X f) :
    1 ≤ unorderedOrbitCount T o L X := by
  obtain ⟨f,hf⟩ := hf
  let s : UnorderedWitness (orbitLengthPredicate T o L X) :=
    ⟨Finset.univ.image f, f,hf,rfl⟩
  change (1:ℝ≥0∞) ≤ ∑' _s : UnorderedWitness (orbitLengthPredicate T o L X), (1:ℝ≥0∞)
  exact ENNReal.le_tsum (f:=fun _ : UnorderedWitness (orbitLengthPredicate T o L X) => (1:ℝ≥0∞)) s

/-- The actual occurrence probability has the true reciprocal-r! source
integral. No count/probability/rate premise or new statistical field is used. -/
theorem twoSide_occurrence_le_integral (MI : MirzakhaniIntegration G H T)
    (RG : MulticurveRestrictionGeometry G H T) {g n r : ℕ}
    (o : T.Orbit g n r) (hD : TwoSide (T.cut o)) (L : ℝ) :
    wpProbability G g n {X | ∃ f : Fin r → H.Primitive g n X,
        orbitLengthPredicate T o L X f} ≤
      (r.factorial:ℝ≥0∞)⁻¹ *
        ∫⁻ X, T.orbitSum o (sumLengthTest r L) X ∂wpProbability G g n := by
  have hm : AEMeasurable (T.orbitSum o (sumLengthTest r L)) (wpProbability G g n) :=
    (MI.orbitSum_measurable o _ (sumLengthTest_measurable r L)).aemeasurable
  have h : wpProbability G g n {X | ∃ f : Fin r → H.Primitive g n X,
      orbitLengthPredicate T o L X f} ≤
      ∫⁻ X, (r.factorial:ℝ≥0∞)⁻¹*T.orbitSum o (sumLengthTest r L) X ∂wpProbability G g n := by
    apply meas_le_lintegral₀ (measurable_const.aemeasurable.mul hm)
    intro X hX
    exact (one_le_unorderedOrbitCount_of_exists T o L X hX).trans
      (unorderedOrbitCount_le_ordered_factorial T RG o hD L X)
  exact h.trans_eq (lintegral_const_mul' _ _ (by simp [Nat.factorial_ne_zero]))

end WP.V5.CompetingCuts
