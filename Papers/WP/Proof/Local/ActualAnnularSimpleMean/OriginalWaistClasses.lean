import Papers.WP.Proof.Local.ActualAnnularSimpleMean.W8
import Papers.WP.Proof.Local.FiniteDensityLaw.W4Nonleading

/-! The actual (W.8) annular subclasses are selected by the cut of each
physical waist. Their WP means transfer class by class on that same source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.AnnularMean
open WP.External WP.External.HyperbolicPacking WP.Critical WP.RandomGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.AnnularBorel WP.V5.Local.TupleIntegral
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.TrueCutExpectation
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.RawFibre

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  {SB : SourceBundle A hc} (W0 : ClassicalWPSource SB) (S : ClassicalBorderedSlices W0)
  {g n : ℕ} (hs : WP.Stable g n)

/-- The weighted sum on actual simple geodesics whose genuine cut has the
specified property. Each unoriented original waist is a single term. -/
def actualWaistClassSum {M : Type*} [AddCommMonoid M]
    (C : MulticurveCutData n 1 → Prop) (R : ℝ) (q : ℝ → M)
    (X : G.Moduli g n (fun _ => 0)) : M :=
  ∑ σ : Window (A.model g n X) 1 R,
    if C (descriptor (A.model g n X) (hc g n X) (chosenWPLift W0 g n hs X)
      (sourceCuspEquivAtWPLift W0 g n hs X) σ) then q ((A.model g n X).curves.length (σ.val 0))
    else 0

/-- The canonical WP certificate gives the very same physical waist sum
as the descriptor used to state the original cutting identity. -/
private theorem actualWaistClassSum_eq_catalogue {M : Type*} [AddCommMonoid M]
    (C : MulticurveCutData n 1 → Prop) (R : ℝ) (q : ℝ → M)
    (X : G.Moduli g n (fun _ => 0)) :
    actualWaistClassSum A hc W0 hs C R q X =
    ∑ σ : Window (A.model g n X) 1 R,
      if C (descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface)
        (sourceCuspEquiv W0 g n hs X) σ) then q ((A.model g n X).curves.length (σ.val 0))
      else 0 := rfl

include W0 S MI in
/-- Exact transfer for a cut-isomorphism invariant selection, measured on
the real source before its original WP probability normalization. -/
theorem actualWaistClassSum_nn_mean
    (C : MulticurveCutData n 1 → Prop)
    (hC : ∀ {D E : MulticurveCutData n 1}, D.Isomorphism E → (C D ↔ C E))
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (R : ℝ) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    Measurable (actualWaistClassSum A hc W0 hs C R q) ∧
      (∫⁻ X, actualWaistClassSum A hc W0 hs C R q X ∂wpProbability G g n) =
        ∫⁻ X, ∑ o : {o : T.Orbit g n 1 // C (T.cut o)},
          T.orbitSum o.val (lengthTest R q) X ∂wpProbability G g n := by
  let β := sourceCuspEquiv W0 g n hs
  have hLabels : SourceLabelsAgree A hc β W0 hs := sourceCuspEquiv_labels W0 g n hs
  let O := {o : T.Orbit g n 1 // C (T.cut o)}
  have hq' : Measurable (fun x : Fin 1 → ℝ => q (x 0)) := hq.comp (measurable_pi_apply 0)
  have hLaw (o : O) := actual_shape_length_weighted_integral A hc T MI W0 S β hs
    hLabels h11 h20 o.val R (fun x => q (x 0)) hq'
  let b := fun (o : O) => trueShapeLengthSum A hc β (T.cut o.val) R (fun x => q (x 0))
  have hPartition (X : G.Moduli g n (fun _ => 0)) :
      actualWaistClassSum A hc W0 hs C R q X = ∑ o : O, b o X := by
    rw [actualWaistClassSum_eq_catalogue]
    unfold b trueShapeLengthSum
    simp only [tsum_fintype]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    let D := descriptor (A.model g n X) (hc g n X) (chosenSourceLift (A.model g n X).surface) (β X) σ
    obtain ⟨o,⟨e⟩,hUnique⟩ := exists_unique_catalogue A T hc X (β X) σ
    by_cases h : C D
    · let o' : O := ⟨o,(hC e).mp h⟩
      rw [ite_eq_left h, Finset.sum_eq_single o']
      · exact (ite_eq_left ⟨e⟩).symm
      · intro p _ hp
        apply ite_eq_right
        exact fun hp' => hp (Subtype.ext (hUnique p.val hp'))
      · simp
    · rw [ite_eq_right h]
      symm
      apply Finset.sum_eq_zero
      intro p _
      apply ite_eq_right
      rintro ⟨ep⟩
      exact h ((hC ep).mpr p.property)
  have hLength (o : O) (X : G.Moduli g n (fun _ => 0)) :
      T.orbitSum o.val (fun x => cutLengthTest 1 R x*q (x 0)) X =
        T.orbitSum o.val (lengthTest R q) X := by
    unfold MulticurveTopology.orbitSum
    apply tsum_congr
    intro γ
    let x := fun i : Fin 1 => H.length (γ.val i)
    have hx : x ∈ cutLengthBox 1 R ↔ x 0 ≤ R := by
      constructor
      · exact fun h => h.2 0
      · intro h
        exact ⟨fun i => (H.length_pos (γ.val i)).le,
          fun i => by simpa only [Fin.eq_zero i] using h⟩
    change cutLengthTest 1 R x*q (x 0) = lengthTest R q x
    by_cases h : x 0 ≤ R
    · rw [cutLengthTest,indicator_of_mem (hx.mpr h),lengthTest,indicator_of_mem (show x 0 ∈ Iic R from h),one_mul]
    · rw [cutLengthTest,indicator_of_notMem (fun hh => h (hx.mp hh)),
        lengthTest,indicator_of_notMem (show x 0 ∉ Iic R from h),zero_mul]
  rw [show actualWaistClassSum A hc W0 hs C R q = (fun X => ∑ o : O, b o X) from funext hPartition]
  refine ⟨Finset.measurable_sum _ (fun o _ => (hLaw o).1),?_⟩
  simp only [wpProbability,lintegral_smul_measure]
  congr 1
  rw [lintegral_finsetSum _ (fun o _ => (hLaw o).1),
    lintegral_finsetSum _ (fun o _ => MI.orbitSum_measurable o.val _ (lengthTest_measurable R q hq))]
  apply Finset.sum_congr rfl
  intro o _
  exact (hLaw o).2.trans (lintegral_congr (hLength o))

/-- The two descriptors describe the same cut genera, including when a loop
does not separate the curve complement. -/
theorem waistClass_nonseparating_invariant {D E : MulticurveCutData n 1}
    (e : D.Isomorphism E) : (D.components = 1 ↔ E.components = 1) := by
  have h : D.components = E.components := by simpa only [Fintype.card_fin] using
    (Fintype.card_congr e.vertexEquiv)
  rw [h]

theorem waistClass_positiveSeparating_invariant {D E : MulticurveCutData n 1}
    (e : D.Isomorphism E) :
    (D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) ↔ (E.components = 2 ∧ ∀ c, 1 ≤ E.genus c) := by
  have h : D.components = E.components := by simpa only [Fintype.card_fin] using
    (Fintype.card_congr e.vertexEquiv)
  constructor
  · intro hD
    refine ⟨h ▸ hD.1,?_⟩
    intro c
    obtain ⟨x,rfl⟩ := e.vertexEquiv.surjective c
    rw [e.genus_eq x]
    exact hD.2 x
  · intro hE
    exact ⟨h.symm ▸ hE.1,fun x => e.genus_eq x ▸ hE.2 (e.vertexEquiv x)⟩

include MI S W0 in
/-- The physical counts at (W.8) equal their same-source WP means for
every nonnegative Borel weight, with the genuine cut classification. -/
theorem original_annular_classes_nn_mean
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (R : ℝ) (q : ℝ → ℝ≥0∞) (hq : Measurable q) :
    let A₀ := actualWaistClassSum A hc W0 hs (fun D => D.components = 1) R q
    let A₁ := actualWaistClassSum A hc W0 hs
      (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R q
    Measurable A₀ ∧ Measurable A₁ ∧
      (∫⁻ X, A₀ X ∂wpProbability G g n) =
        (∫⁻ X, WP.V5.Stage1.NonseparatingMean.curveSum T X R q ∂wpProbability G g n) ∧
      (∫⁻ X, A₁ X ∂wpProbability G g n) =
        (∫⁻ X, WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R q ∂wpProbability G g n) := by
  have h₀ := actualWaistClassSum_nn_mean A hc T MI W0 S hs (fun D => D.components = 1)
    (fun e => waistClass_nonseparating_invariant e) h11 h20 R q hq
  have h₁ := actualWaistClassSum_nn_mean A hc T MI W0 S hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c)
    (fun e => waistClass_positiveSeparating_invariant e) h11 h20 R q hq
  simp_rw [WP.V5.Stage1.NonseparatingMean.curveSum_eq_orbitSum,
    WP.V5.Stage1.PositiveSeparatingMean.curveSum_eq_orbitSum]
  refine ⟨h₀.1,h₁.1,h₀.2.trans ?_,h₁.2.trans ?_⟩
  · apply lintegral_congr
    intro X
    congr 1
    ext x; simp
  · apply lintegral_congr
    intro X
    congr 1
    ext x; simp

/-- The planar side is the genuine zero-genus component of the actual
separating cut. The label on that component does not affect the test. -/
theorem waistClass_planarSeparating_invariant {D E : MulticurveCutData n 1}
    (e : D.Isomorphism E) :
    (D.components = 2 ∧ ∃ c, D.genus c = 0) ↔ (E.components = 2 ∧ ∃ c, E.genus c = 0) := by
  have h : D.components = E.components := by simpa only [Fintype.card_fin] using
    (Fintype.card_congr e.vertexEquiv)
  constructor
  · rintro ⟨hD,c,hc⟩
    exact ⟨h ▸ hD,e.vertexEquiv c,(e.genus_eq c).trans hc⟩
  · rintro ⟨hE,c,hc⟩
    obtain ⟨x,rfl⟩ := e.vertexEquiv.surjective c
    exact ⟨h.symm ▸ hE,x,(e.genus_eq x).symm.trans hc⟩

/-- All simple waists in the same (W.8) source are assigned exactly once:
nonseparating, separating with two positive genera, or separating with a
planar side. The split is pointwise and admits arbitrary signed weights. -/
theorem actual_waist_classes_partition {M : Type*} [AddCommMonoid M]
    (R : ℝ) (q : ℝ → M) (X : G.Moduli g n (fun _ => 0)) :
    actualSimpleSum (A.model g n X) R q =
      actualWaistClassSum A hc W0 hs (fun D => D.components = 1) R q X +
        actualWaistClassSum A hc W0 hs (fun D => D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) R q X +
        actualWaistClassSum A hc W0 hs (fun D => D.components = 2 ∧ ∃ c, D.genus c = 0) R q X := by
  let B := A.model g n X
  have hSum : actualSimpleSum B R q = ∑ σ : Window B 1 R, q (B.curves.length (σ.val 0)) := by
    symm
    calc
      _ = ∑ γ : {γ : B.curves.Primitive // γ ∈ actualSimpleFamily B R},
            q (B.curves.length γ.val) := (oneWindowEquiv B R).sum_comp _
      _ = _ := (Finset.sum_subtype (actualSimpleFamily B R) (fun _ => Iff.rfl)
        (fun γ => q (B.curves.length γ))).symm
  rw [hSum]
  simp only [actualWaistClassSum_eq_catalogue]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  let l := chosenSourceLift B.surface
  let β := sourceCuspEquiv W0 g n hs X
  let D := descriptor B (hc g n X) l β σ
  let v := q (B.curves.length (σ.val 0))
  change v = ((@ite M (D.components = 1) (Classical.propDecidable _) v 0) +
    (@ite M (D.components = 2 ∧ ∀ c, 1 ≤ D.genus c) (Classical.propDecidable _) v 0)) +
    (@ite M (D.components = 2 ∧ ∃ c, D.genus c = 0) (Classical.propDecidable _) v 0)
  have hD : D.ConnectedWithin Finset.univ := descriptor_connected B (hc g n X) l β σ
  rcases OneEdgeCut.components_one_or_two D hD with h₁ | h₂
  · simp [h₁]
  · by_cases hp : ∀ c, 1 ≤ D.genus c
    · have h0 : ¬ ∃ c, D.genus c = 0 := by
        rintro ⟨c,hc⟩
        have hpos := hp c
        omega
      simp [h₂,hp,h0]
    · have h0 : ∃ c, D.genus c = 0 := by
        push Not at hp
        obtain ⟨c,hc⟩ := hp
        exact ⟨c,by omega⟩
      simp [h₂,hp,h0]

end WP.V5.AnnularMean
