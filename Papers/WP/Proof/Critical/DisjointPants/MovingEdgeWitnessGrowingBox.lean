import Papers.WP.Proof.Critical.CutGrowingBox
import Papers.WP.Proof.Critical.DisjointPants.MovingEdgeMarkedWitnessIntegral
import Papers.WP.Proof.Critical.TrueCutExpectation.CatalogueMajorant

/-! For (K.12), sum the actual augmented cut in the ambient unmarked
WP space. A bounded non-pants component is enough to apply the original
exceptional graph estimate, even when some of its cuffs were old labels
of the marked complement. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.Critical.DisjointPants

open WP.External WP.Critical WP.V5.Stage1.TrueCutExpectation
open Set Filter Finset MeasureTheory
open scoped Classical BigOperators ENNReal _root_.Topology

universe u v w z

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

private theorem movingWitnessLengthTest_le_cutLengthTest {k : ℕ}
    (ι : Fin r ↪ Fin k) (I : Fin r → Set ℝ) (B L : ℝ)
    (hI : ∀ i, I i ⊆ Set.Icc 0 L) (hB : B ≤ L)
    (x : Fin k → ℝ) (hx : ∀ i, 0 ≤ x i) :
    movingWitnessLengthTest ι I B x ≤ cutLengthTest k L x := by
  by_cases h : x ∈ movingWitnessLengthBox ι I B
  · have hbox : x ∈ cutLengthBox k L := ⟨hx,fun j => by
      by_cases hj : j ∈ Set.range ι
      · obtain ⟨i,rfl⟩ := hj
        exact (hI i (h.1 i)).2
      · have hm : j ∈ univ.filter (· ∉ Set.range ι) := mem_filter.mpr ⟨mem_univ _,hj⟩
        exact ((single_le_sum (fun i _ => hx i) hm).trans h.2).trans hB⟩
    simp only [movingWitnessLengthTest,cutLengthTest,indicator_of_mem h,indicator_of_mem hbox,le_refl]
  · simp only [movingWitnessLengthTest,indicator_of_notMem h,zero_le]

private theorem witness_slice_le_complex_family {k : ℕ}
    (W : (Fin r ↪ Fin k) → T.Orbit g n k → Prop)
    (C : ℝ) (hr : 1 ≤ k) (hg : k + Nat.ceil C + 3 ≤ g)
    (hW : ∀ ι o, W ι o → Nonempty (NumericBadRoot (T.cut o) C))
    (I : Fin r → Set ℝ) (B L : ℝ)
    (hI : ∀ i, I i ⊆ Set.Icc 0 L) (hB : B ≤ L) (X : G.Moduli g n (fun _=>0)) :
    (∑' m : Σ ι : Fin r ↪ Fin k, {o : T.Orbit g n k // W ι o},
      T.orbitSum m.2.val (movingWitnessLengthTest m.1 I B) X) ≤
      (Fintype.card (Fin r ↪ Fin k):ℝ≥0∞) *
        (badCutFamilyCount T k L X + markedCutFamilyCount T k L X) := by
  let M := Σ ι : Fin r ↪ Fin k, {o : T.Orbit g n k // W ι o}
  let root (m : M) : NumericBadRoot (T.cut m.2.val) C := Classical.choice (hW m.1 m.2.val m.2.property)
  have hCover (m : M) : ∃ j : ComplexIndex T (g:=g) (n:=n) (r:=k), complexOrbit T j = m.2.val :=
    exists_complex_index T C hr hg m.2.val (root m)
  let f (m : M) : (Fin r ↪ Fin k) × ComplexIndex T (g:=g) (n:=n) (r:=k) :=
    (m.1,(hCover m).choose)
  have hRead (m : M) : complexOrbit T (f m).2 = m.2.val := (hCover m).choose_spec
  have hinj : Function.Injective f := by
    intro m q he
    have hi : m.1 = q.1 := congrArg Prod.fst he
    have ho : m.2.val = q.2.val :=
      (hRead m).symm.trans ((congrArg (fun p => complexOrbit T p.2) he).trans (hRead q))
    cases m with
    | mk i m =>
      cases q with
      | mk j q =>
        dsimp only at hi ho
        subst j
        exact congrArg (Sigma.mk i) (Subtype.ext ho)
  let weight (p : (Fin r ↪ Fin k) × ComplexIndex T (g:=g) (n:=n) (r:=k)) :=
    T.orbitSum (complexOrbit T p.2) (cutLengthTest k L) X
  calc
    _ ≤ ∑' m : M, weight (f m) := by
      apply ENNReal.tsum_le_tsum
      intro m
      change T.orbitSum m.2.val _ X ≤ T.orbitSum (complexOrbit T (f m).2) _ X
      rw [hRead]
      unfold MulticurveTopology.orbitSum
      exact ENNReal.tsum_le_tsum (fun γ => movingWitnessLengthTest_le_cutLengthTest
        m.1 I B L hI hB _ (fun i => (H.length_pos (γ.val i)).le))
    _ ≤ ∑' p, weight p := ENNReal.tsum_comp_le_tsum_of_injective hinj weight
    _ = _ := by
      rw [ENNReal.tsum_prod',tsum_fintype]
      simp only [weight,sum_const,card_univ,nsmul_eq_mul]
      congr 1
      rw [tsum_fintype,Fintype.sum_sum_type]
      simpa only [tsum_fintype,complexOrbit,Sum.elim_inl,Sum.elim_inr] using
        congrArg₂ (· + ·) (badCutOrbitIndex_tsum_eq T L X) (markedCutOrbitIndex_tsum_eq T L X)

/-- The original order of the old waist slots costs only a finite factor.
The new slots are controlled by their total physical length. -/
theorem moving_marked_witness_le_complex_family
    (W : ∀ ν : Fin 3, (Fin r ↪ Fin (r+ν.val)) → T.Orbit g n (r+ν.val) → Prop)
    (C : ℝ) (hr : 1 ≤ r) (hg : (r+2) + Nat.ceil C + 3 ≤ g)
    (hW : ∀ ν ι o, W ν ι o → Nonempty (NumericBadRoot (T.cut o) C))
    (I : Fin r → Set ℝ) (B L : ℝ)
    (hI : ∀ i, I i ⊆ Set.Icc 0 L) (hB : B ≤ L) (X : G.Moduli g n (fun _=>0)) :
    movingMarkedWitnessCount T W I B X ≤
      (∑ ν : Fin 3, (Fintype.card (Fin r ↪ Fin (r+ν.val)) : ℝ≥0∞)) *
        boundedComplexCutFamilyCount T (r+2) L X := by
  rw [sum_mul]
  unfold movingMarkedWitnessCount MovingWitnessMark
  rw [Fintype.sum_sigma]
  apply sum_le_sum
  intro ν _
  have hν : ν.val ≤ 2 := by have := ν.isLt; omega
  have hk : 1 ≤ r+ν.val := by omega
  have hkg : r+ν.val+Nat.ceil C+3 ≤ g := by omega
  have hs := witness_slice_le_complex_family T (W ν) C hk hkg (hW ν) I B L hI hB X
  rw [tsum_fintype] at hs
  refine hs.trans (mul_le_mul' le_rfl ?_)
  unfold boundedComplexCutFamilyCount
  exact single_le_sum (f := fun k => badCutFamilyCount T k L X + markedCutFamilyCount T k L X)
    (fun _ _ => zero_le) (mem_Icc.mpr ⟨hk,by omega⟩)


/-- Distinct incidences on the actual three-holed planar piece give the
bounded non-pants marker on the ambient cut. The incidences may be the
two half-sides of one curve. -/
theorem complex_witness_of_planar_three_boundary_two_sides {k : ℕ}
    (D : MulticurveCutData n k) (v : Fin D.components)
    (hGenus : D.genus v = 0) (hBoundary : D.boundaryCount v = 3)
    {a b : Fin k × Fin 2} (ha : D.edgeVertex a = v) (hb : D.edgeVertex b = v) (hab : a ≠ b) :
    Nonempty (NumericBadRoot D 1) := by
  let f (i : Fin 2) : {s : Fin k × Fin 2 // D.edgeVertex s = v} :=
    if i = 0 then ⟨a,ha⟩ else ⟨b,hb⟩
  have hf : Function.Injective f := by
    intro i j he
    have he' := congrArg Subtype.val he
    fin_cases i <;> fin_cases j <;> simp [f,hab,Ne.symm hab] at he' ⊢
  have hDegree := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hDegree
  refine ⟨⟨v,?_,fun h => ?_⟩⟩
  · simp [WP.complexity,hGenus,hBoundary]
  · change 2 ≤ CutGraphData.degree D v at hDegree
    omega

/-- Exact normalized WP expectation of the actual marked witness count
tends to zero with a growing complexity cap on the non-pants component.
The cap is only used to rule out the unique large-genus vertex, while
the number of physical cut curves remains fixed. -/
theorem moving_marked_witness_tendsto_zero_of_growing_complexity
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (hr : 1 ≤ r)
    (n : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ A * Real.sqrt g)
    (I : ℕ → Fin r → Set ℝ) (B L : ℕ → ℝ)
    (hL : ∀ᶠ g in atTop, 0 ≤ L g)
    (hlog : Tendsto (fun g => L g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hI : ∀ᶠ g in atTop, ∀ i, I g i ⊆ Set.Icc 0 (L g))
    (hB : ∀ᶠ g in atTop, B g ≤ L g)
    (W : (g : ℕ) → ∀ ν : Fin 3, (Fin r ↪ Fin (r+ν.val)) →
      T.Orbit g (n g) (r+ν.val) → Prop)
    (C : ℕ → ℝ) (hGenus : ∀ᶠ g in atTop, r+2+Nat.ceil (C g)+3 ≤ g)
    (hW : ∀ᶠ g in atTop, ∀ ν ι o,
      W g ν ι o → Nonempty (NumericBadRoot (T.cut o) (C g))) :
    Tendsto (fun g => ∫⁻ X, movingMarkedWitnessCount T (W g) (I g) (B g) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
  let M := ∑ ν : Fin 3, (Fintype.card (Fin r ↪ Fin (r+ν.val)) : ℝ≥0∞)
  have hlim := bounded_complex_cut_growing_box_tendsto_zero T MI (r+2) L hL hlog n A hA hn
  have hUpper : Tendsto (fun g => M * ∫⁻ X, boundedComplexCutFamilyCount T (r+2) (L g) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) := by
    have hM : M ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.natCast_ne_top _)
    simpa only [mul_zero] using (ENNReal.Tendsto.const_mul hlim (Or.inr hM))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall (fun _ => bot_le)) ?_
  filter_upwards [hW,hI,hB,hGenus] with g hw hi hb hg
  refine (lintegral_mono (moving_marked_witness_le_complex_family T (W g) (C g) hr hg hw
    (I g) (B g) (L g) hi hb)).trans_eq ?_
  exact lintegral_const_mul _ (boundedComplexCutFamilyCount_measurable T MI _ _)

/-- Exact normalized WP expectation of the actual marked witness count
tends to zero once each allowed augmented cut contains a bounded
non-pants component. No counting rate is a premise. -/
theorem moving_marked_witness_tendsto_zero_of_complex_component
    (MI : MirzakhaniIntegration G H T) (r : ℕ) (hr : 1 ≤ r)
    (n : ℕ → ℕ) (A : ℝ) (hA : 0 < A)
    (hn : ∀ᶠ g in atTop, 1 ≤ n g ∧ (n g : ℝ) ≤ A * Real.sqrt g)
    (I : ℕ → Fin r → Set ℝ) (B L : ℕ → ℝ)
    (hL : ∀ᶠ g in atTop, 0 ≤ L g)
    (hlog : Tendsto (fun g => L g/Real.log (g:ℝ)) atTop (𝓝 0))
    (hI : ∀ᶠ g in atTop, ∀ i, I g i ⊆ Set.Icc 0 (L g))
    (hB : ∀ᶠ g in atTop, B g ≤ L g)
    (W : (g : ℕ) → ∀ ν : Fin 3, (Fin r ↪ Fin (r+ν.val)) →
      T.Orbit g (n g) (r+ν.val) → Prop)
    (C : ℝ) (hW : ∀ᶠ g in atTop, ∀ ν ι o,
      W g ν ι o → Nonempty (NumericBadRoot (T.cut o) C)) :
    Tendsto (fun g => ∫⁻ X, movingMarkedWitnessCount T (W g) (I g) (B g) X
      ∂wpProbability G g (n g)) atTop (𝓝 0) :=
  moving_marked_witness_tendsto_zero_of_growing_complexity T MI r hr n A hA hn I B L
    hL hlog hI hB W (fun _ => C) (eventually_ge_atTop (r+2+Nat.ceil C+3)) hW

end WP.V5.Critical.DisjointPants
