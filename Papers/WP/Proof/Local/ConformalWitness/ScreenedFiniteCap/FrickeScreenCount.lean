import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeScreenBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SeparationBorel
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspDepth
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.SimpleWaistBorel
import Papers.WP.Proof.Local.BallBorel.WholePrimitiveBound

/-! The root-in-cap screen is a Borel count of actual unoriented primitive
waists. The mixed Fricke screen and all geometric tests are applied to
the same intrinsic side subgroup. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.DeckPathBorel WP.V5.Local.AxisIntersection
open WP.V5.Local.BallBorel WP.V5.Local.SamplingCounting WP.V5.Local.Statements

variable {R : CofiniteSurfaceGroup} {n : ℕ} (S : PeripheralSystem R.val n)
  (Z : Set (Fin n)) (σ : Set (TotalModuli S Z))

/-- The literal root-in-cap screen on the chosen finite separating side
of one actual simple primitive waist. -/
def frickeScreenedSide (k : ℕ) (d L t : ℝ) (p : WaistSideRoot) : Prop :=
  IsPrimitiveIn p.val.1.1.val.group p.val.1.2 ∧
    hasSimpleWaistTrace p.val.1.1 p.val.1.2 ∧
    waistSeparates p ∧ pslWaistLength p.val.1.2 ∈ Icc d L ∧
    (hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬hasAtLeastCuspClasses (waistSideGroup p) (k + 1)) ∧
    waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤ ∧
    groupInFrickeScreen S Z σ (waistSideGroup p) ∧ ¬waistSideDeepCusp p t

theorem measurableSet_frickeScreenedSide
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t : ℝ) :
    MeasurableSet {p : WaistSideRoot | frickeScreenedSide S Z σ k d L t p} := by
  have hBase : Measurable (fun p : WaistSideRoot => p.val.1) :=
    measurable_fst.comp measurable_subtype_coe
  have hL : Measurable (fun p : WaistSideRoot => pslWaistLength p.val.1.2) :=
    measurable_pslWaistLength.comp (measurable_snd.comp hBase)
  have hArea : MeasurableSet {p : WaistSideRoot | waistOpenSideArea p.val.1.1 p.val.1.2 p.val.2 ≠ ⊤} :=
    ((measurable_waistOpenSideArea.comp measurable_subtype_coe) (measurableSet_singleton ⊤)).compl
  have hDepth : MeasurableSet {p : WaistSideRoot | ¬waistSideDeepCusp p t} :=
    (measurableSet_waistSideDeepCusp.preimage (measurable_id.prodMk (measurable_const (a := t)))).compl
  exact (measurableSet_primitiveRelation.preimage hBase).inter
    ((measurableSet_hasSimpleWaistTrace.preimage hBase).inter
      (measurableSet_waistSeparates.inter ((hL measurableSet_Icc).inter
        ((measurableSet_waistSide_hasExactCuspCount k).inter
          (hArea.inter ((measurableSet_waistSideInFrickeScreen S Z b hb σ hσ).inter hDepth))))))

/-- A waist representative with a qualifying root in its literal side,
within the stated primitive displacement window. -/
def rootFrickeScreenedWaist (k : ℕ) (d L t B : ℝ) (G : SurfaceGroup) (a : PSL2) : Prop :=
  displacement a ≤ B ∧ ∃ p : WaistSideRoot, p.val = ((G, a), UpperHalfPlane.I) ∧
    frickeScreenedSide S Z σ k d L t p

theorem measurableSet_rootFrickeScreenedWaist
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t B : ℝ) :
    MeasurableSet {q : SurfaceGroup × PSL2 | rootFrickeScreenedWaist S Z σ k d L t B q.1 q.2} := by
  let A : Set WaistSideRoot := {p | frickeScreenedSide S Z σ k d L t p}
  have hA : MeasurableSet A := measurableSet_frickeScreenedSide S Z σ b hb hσ k d L t
  have hRoot : MeasurableEmbedding (fun p : WaistSideRoot => p.val) :=
    MeasurableEmbedding.subtype_coe measurableSet_waistSideRoot
  have hB : MeasurableSet {q : SurfaceGroup × PSL2 | displacement q.2 ≤ B} := by
    have hMove : Continuous (fun q : SurfaceGroup × PSL2 => q.2 • UpperHalfPlane.I) :=
      continuous_snd.smul continuous_const
    exact (isClosed_le (continuous_const.dist hMove) continuous_const).measurableSet
  let I (q : SurfaceGroup × PSL2) := (q, UpperHalfPlane.I)
  have hI : Measurable I := measurable_id.prodMk measurable_const
  have hEq : {q : SurfaceGroup × PSL2 | ∃ p : WaistSideRoot, p.val = ((q.1, q.2), UpperHalfPlane.I) ∧
      frickeScreenedSide S Z σ k d L t p} = I ⁻¹' ((fun p : WaistSideRoot => p.val) '' A) := by
    ext q
    change (∃ p : WaistSideRoot, p.val = (q, UpperHalfPlane.I) ∧ p ∈ A) ↔
      ∃ p : WaistSideRoot, p ∈ A ∧ p.val = (q, UpperHalfPlane.I)
    exact exists_congr fun _ => and_comm
  have hP := (hRoot.measurableSet_image.mpr hA).preimage hI
  rw [← hEq] at hP
  exact hB.inter hP

/-- The integer count is across actual unoriented original classes, not
across deck conjugates that name the same closed geodesic. -/
def hasAtLeastRootFrickeScreenedWaists
    (k : ℕ) (d L t B : ℝ) (G : SurfaceGroup) (j : ℕ) : Prop :=
  ∃ a : Fin j → PSL2, (∀ i, rootFrickeScreenedWaist S Z σ k d L t B G (a i)) ∧
    Pairwise fun i l => ¬cuspConjugate G (a i) (a l)

theorem measurableSet_pairwise_waist_witnesses
    (Q : SurfaceGroup → PSL2 → Prop)
    (hQ : MeasurableSet {q : SurfaceGroup × PSL2 | Q q.1 q.2})
    (hDeck : ∀ G a, Q G a → a ∈ G.val.group) (j : ℕ) :
    MeasurableSet {G : SurfaceGroup | ∃ a : Fin j → PSL2, (∀ i, Q G (a i)) ∧
      Pairwise fun i l => ¬cuspConjugate G (a i) (a l)} := by
  let A : Set (SurfaceGroup × (Fin j → PSL2)) :=
    {p | (∀ i, Q p.1 (p.2 i)) ∧ Pairwise fun i l => ¬cuspConjugate p.1 (p.2 i) (p.2 l)}
  have h₁ : MeasurableSet {p : SurfaceGroup × (Fin j → PSL2) | ∀ i, Q p.1 (p.2 i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => hQ.preimage
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have h₂ : MeasurableSet {p : SurfaceGroup × (Fin j → PSL2) |
      Pairwise fun i l => ¬cuspConjugate p.1 (p.2 i) (p.2 l)} := by
    simp only [Pairwise, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun l =>
      MeasurableSet.iInter fun _ => ?_
    have hf : Measurable (fun p : SurfaceGroup × (Fin j → PSL2) =>
        (p.1, p.2 i, p.2 l)) :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply l).comp measurable_snd))
    change MeasurableSet ((fun p : SurfaceGroup × (Fin j → PSL2) =>
      (p.1, p.2 i, p.2 l)) ⁻¹' {p | cuspConjugate p.1 p.2.1 p.2.2})ᶜ
    exact (measurableSet_cuspConjugate.preimage hf).compl
  have hA : MeasurableSet A := h₁.inter h₂
  have h := measurableSet_exists_deckTuple j id measurable_id A hA
  convert h using 1
  ext G
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, fun i => hDeck G (a i) (ha i), ha, hp⟩
  · rintro ⟨a, _, ha, hp⟩
    exact ⟨a, ha, hp⟩

theorem measurableSet_hasAtLeastRootFrickeScreenedWaists
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t B : ℝ) (j : ℕ) :
    MeasurableSet {G : SurfaceGroup | hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j} := by
  apply measurableSet_pairwise_waist_witnesses (rootFrickeScreenedWaist S Z σ k d L t B)
    (measurableSet_rootFrickeScreenedWaist S Z σ b hb hσ k d L t B)
  rintro G a ⟨_, p, he, _⟩
  have hh := p.property.1
  rwa [he] at hh

/-- The number of original unoriented qualifying waists represented in the
bounded primitive window. -/
def rootFrickeScreenedWaistCount (k : ℕ) (d L t B : ℝ) (G : SurfaceGroup) : ℕ :=
  sSup {j | hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j}

private theorem frickeScreenCount_upper_bound
    (k : ℕ) (d L t B : ℝ) (G : SurfaceGroup)
    (hfin : (primitiveWindow G.val.group B).Finite)
    (j : ℕ) (hj : hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j) :
    j ≤ hfin.toFinset.card := by
  classical
  obtain ⟨a, ha, hDistinct⟩ := hj
  let f (i : Fin j) : ↥hfin.toFinset := ⟨a i, hfin.mem_toFinset.mpr (by
    obtain ⟨hB, p, he, hS⟩ := ha i
    have hp := hS.1
    rw [he] at hp
    exact ⟨hp, hB⟩)⟩
  have hInj : Function.Injective f := by
    intro i l he
    by_contra h
    have hEq : a i = a l := congrArg Subtype.val he
    exact hDistinct h ⟨1, G.val.group.one_mem, Or.inl (by simpa only [one_mul, inv_one, mul_one] using hEq.symm)⟩
  simpa using Fintype.card_le_of_injective f hInj

theorem le_rootFrickeScreenedWaistCount_iff
    (k : ℕ) (d L t B : ℝ) (G : SurfaceGroup) (j : ℕ) :
    j ≤ rootFrickeScreenedWaistCount S Z σ k d L t B G ↔
      hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j := by
  let : DiscreteTopology (Deck G) := G.property.1
  let H := {i | hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G i}
  have hfin := finite_primitiveWindow G.val.group B
  have hBound : BddAbove H := ⟨hfin.toFinset.card,
    fun j hj => frickeScreenCount_upper_bound S Z σ k d L t B G hfin j hj⟩
  have hN : H.Nonempty := ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  change j ≤ sSup H ↔ j ∈ H
  constructor
  · intro h
    obtain ⟨a, ha, hP⟩ := Nat.sSup_mem hN hBound
    let f : Fin j → Fin (sSup H) := Fin.castLE h
    have hf : Function.Injective f := fun _ _ he => Fin.ext (congrArg (fun r : Fin (sSup H) => r.val) he)
    exact ⟨a ∘ f, fun i => ha (f i), fun i l hi => hP (fun he => hi (hf he))⟩
  · exact fun hj => le_csSup hBound hj

theorem measurable_rootFrickeScreenedWaistCount
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (hσ : MeasurableSet σ) (k : ℕ) (d L t B : ℝ) :
    Measurable (rootFrickeScreenedWaistCount S Z σ k d L t B) := by
  apply measurable_to_countable'
  intro j
  have he : {G : SurfaceGroup | rootFrickeScreenedWaistCount S Z σ k d L t B G = j} =
      {G : SurfaceGroup | hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j} \
        {G : SurfaceGroup | hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G (j + 1)} := by
    ext G
    simp only [mem_ofPred_eq, mem_sdiff, ← le_rootFrickeScreenedWaistCount_iff]
    omega
  change MeasurableSet {G : SurfaceGroup | rootFrickeScreenedWaistCount S Z σ k d L t B G = j}
  rw [he]
  exact (measurableSet_hasAtLeastRootFrickeScreenedWaists S Z σ b hb hσ k d L t B j).diff
    (measurableSet_hasAtLeastRootFrickeScreenedWaists S Z σ b hb hσ k d L t B (j + 1))

/-- The same uniform primitive-window constant bounds the actual
unoriented screen count, independently of the moduli screen. -/
theorem uniform_rootFrickeScreenedWaistCount_bound (B : ℝ) (hB : 0 ≤ B) :
    ∃ M : ℕ, ∀ (k : ℕ) (d L t : ℝ) (G : SurfaceGroup),
      rootFrickeScreenedWaistCount S Z σ k d L t B G ≤ M := by
  obtain ⟨M, hM⟩ := rootedPrimitiveBoundTarget.1 B hB
  refine ⟨M, fun k d L t G => ?_⟩
  obtain ⟨hf, hcard⟩ := hM G.val.group G.property.1 G.property.2
  let j := rootFrickeScreenedWaistCount S Z σ k d L t B G
  have hj : hasAtLeastRootFrickeScreenedWaists S Z σ k d L t B G j :=
    (le_rootFrickeScreenedWaistCount_iff S Z σ k d L t B G j).mp le_rfl
  have hjM := frickeScreenCount_upper_bound S Z σ k d L t B G hf j hj
  rw [← Set.ncard_eq_toFinset_card _ hf] at hjM
  exact hjM.trans hcard

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
