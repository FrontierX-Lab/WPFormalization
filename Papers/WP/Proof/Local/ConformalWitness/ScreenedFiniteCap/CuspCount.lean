import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Local.DeckPathBorel.Tuple
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Local.CuspLabels.Axial
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.Geometry.ParabolicCuspConjugacy

/-! Detect the exact number of original primitive parabolic classes in a
varying side group without picking a measurable list of cusp generators. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.DeckPathBorel WP.V5.Local.SamplingCounting
open WP.V5.Local.CuspLabels WP.V5.Local.AxisIntersection WP.V5.ReindexedCut
open WP.Geometry.HyperbolicCusps

theorem measurableSet_primitiveParabolic :
    MeasurableSet {p : SurfaceGroup × PSL2 | IsPrimitiveIn p.1.val.group p.2 ∧ IsParabolicPSL p.2} := by
  have he : {p : SurfaceGroup × PSL2 | IsPrimitiveIn p.1.val.group p.2 ∧ IsParabolicPSL p.2} =
      {p : SurfaceGroup × PSL2 | IsPrimitiveIn p.1.val.group p.2} ∩
        {p : SurfaceGroup × PSL2 | IsAxial p.2}ᶜ := by
    ext p
    constructor
    · exact fun h => ⟨h.1, parabolic_not_axial h.2⟩
    · rintro ⟨hp, h⟩
      exact ⟨hp, (parabolic_iff_not_axial_of_deck p.1 p.2 hp.1 hp.2.1).mpr h⟩
  rw [he]
  exact measurableSet_primitiveRelation.inter (measurableSet_isAxial.preimage measurable_snd).compl

/-- The actual unoriented cusp conjugacy test in the same group. -/
def cuspConjugate (Γ : SurfaceGroup) (a b : PSL2) : Prop :=
  ∃ d : PSL2, d ∈ Γ.val.group ∧ (b = d * a * d⁻¹ ∨ b = d * a⁻¹ * d⁻¹)

theorem measurableSet_cuspConjugate :
    MeasurableSet {p : SurfaceGroup × (PSL2 × PSL2) | cuspConjugate p.1 p.2.1 p.2.2} := by
  let X := (SurfaceGroup × (PSL2 × PSL2)) × PSL2
  have hForward : MeasurableSet {q : X | q.1.2.2 = q.2 * q.1.2.1 * q.2⁻¹} :=
    measurableSet_eq_fun measurable_fst.snd.snd
      ((measurable_snd.mul measurable_fst.snd.fst).mul measurable_snd.inv)
  have hBack : MeasurableSet {q : X | q.1.2.2 = q.2 * q.1.2.1⁻¹ * q.2⁻¹} :=
    measurableSet_eq_fun measurable_fst.snd.snd
      ((measurable_snd.mul measurable_fst.snd.fst.inv).mul measurable_snd.inv)
  exact measurableSet_exists_deck Prod.fst measurable_fst _ (hForward.union hBack)

private theorem cuspConjugate_iff {Γ : SurfaceGroup} (a b : Deck Γ) :
    cuspConjugate Γ a.val b.val ↔ pslConjugateOrInverse a b := by
  constructor
  · rintro ⟨d, hd, hf | hf⟩
    · exact ⟨⟨d, hd⟩, Or.inl (Subtype.ext hf)⟩
    · exact ⟨⟨d, hd⟩, Or.inr (Subtype.ext hf)⟩
  · rintro ⟨d, hf | hf⟩
    · exact ⟨d.val, d.property, Or.inl (congrArg Subtype.val hf)⟩
    · exact ⟨d.val, d.property, Or.inr (congrArg Subtype.val hf)⟩

/-- At least n distinct original primitive parabolic classes. The group
in the conjugacy test is the side's actual stabilizer. -/
def hasAtLeastCuspClasses (Γ : SurfaceGroup) (n : ℕ) : Prop :=
  ∃ a : Fin n → PSL2, (∀ i, IsPrimitiveIn Γ.val.group (a i) ∧ IsParabolicPSL (a i)) ∧
    Pairwise fun i j => ¬ cuspConjugate Γ (a i) (a j)

theorem measurableSet_hasAtLeastCuspClasses (n : ℕ) :
    MeasurableSet {Γ : SurfaceGroup | hasAtLeastCuspClasses Γ n} := by
  let A : Set (SurfaceGroup × (Fin n → PSL2)) :=
    {p | (∀ i, IsPrimitiveIn p.1.val.group (p.2 i) ∧ IsParabolicPSL (p.2 i)) ∧
      Pairwise fun i j => ¬ cuspConjugate p.1 (p.2 i) (p.2 j)}
  have hEvery : MeasurableSet {p : SurfaceGroup × (Fin n → PSL2) |
      ∀ i, IsPrimitiveIn p.1.val.group (p.2 i) ∧ IsParabolicPSL (p.2 i)} := by
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_primitiveParabolic.preimage
      (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hPair : MeasurableSet {p : SurfaceGroup × (Fin n → PSL2) |
      Pairwise fun i j => ¬ cuspConjugate p.1 (p.2 i) (p.2 j)} := by
    simp only [Pairwise, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => ?_
    have hMap : Measurable (fun p : SurfaceGroup × (Fin n → PSL2) => (p.1, (p.2 i, p.2 j))) :=
      measurable_fst.prodMk (((measurable_pi_apply i).comp measurable_snd).prodMk
        ((measurable_pi_apply j).comp measurable_snd))
    exact (measurableSet_cuspConjugate.preimage hMap).compl
  have hA : MeasurableSet A := hEvery.inter hPair
  have h := measurableSet_exists_deckTuple n id measurable_id A hA
  have he : {Γ : SurfaceGroup | hasAtLeastCuspClasses Γ n} =
      {Γ : SurfaceGroup | ∃ a : Fin n → PSL2, (∀ i, a i ∈ (id Γ).val.group) ∧ (Γ, a) ∈ A} := by
    ext Γ
    constructor
    · rintro ⟨a, hp, hPair⟩
      exact ⟨a, fun i => (hp i).1.1, hp, hPair⟩
    · rintro ⟨a, _, hp, hPair⟩
      exact ⟨a, hp, hPair⟩
  rw [he]
  exact h

private theorem generator_primitive {Γ : SurfaceGroup} {k : ℕ}
    (P : PeripheralSystem Γ k) (j : Fin k) : IsPrimitiveIn Γ.val.group (P.generator j).val := by
  refine ⟨(P.generator j).property, fun h => (P.primitive j).1 (Subtype.ext h), ?_⟩
  intro a ha m hm he
  exact (P.primitive j).2 ⟨a, ha⟩ m hm (Subtype.ext he)

/-- The Borel witness is the ordinary intrinsic cusp count whenever a
peripheral system labels the original actual group. -/
theorem hasAtLeastCuspClasses_iff_of_peripherals (Γ : SurfaceGroup) (n : ℕ) {k : ℕ}
    (P : PeripheralSystem Γ k) : hasAtLeastCuspClasses Γ n ↔ n ≤ k := by
  constructor
  · rintro ⟨a, hp, hd⟩
    let g (i : Fin n) : Deck Γ := ⟨a i, (hp i).1.1⟩
    have hMatch (i : Fin n) : ∃ j, pslConjugateOrInverse (P.generator j) (g i) := by
      obtain ⟨j, b, m, _, hm⟩ := (P.complete (g i)).mp (hp i).2
      let h : Deck Γ →* Deck Γ := (MulAut.conj b).toMonoidHom
      have hm' : g i = h (P.generator j) ^ m := by
        rw [← map_zpow]
        exact hm
      have hi : g i ≠ 1 := fun he => (hp i).1.2.1 (congrArg Subtype.val he)
      have hPrim (w : Deck Γ) (s : ℕ) (hs : 2 ≤ s) : w ^ s ≠ g i :=
        fun he => (hp i).1.2.2 w.val w.property s hs (congrArg Subtype.val he)
      rcases primitive_zpow_exponent (h (P.generator j)) (g i) hi hPrim m hm' with h₁ | h₁
      · refine ⟨j, b, Or.inl ?_⟩
        rw [h₁, zpow_one] at hm'
        exact hm'
      · refine ⟨j, b, Or.inr ?_⟩
        rw [h₁, zpow_neg_one, ← map_inv] at hm'
        exact hm'
    choose j hj using hMatch
    have hInj : Function.Injective j := by
      intro i l he
      by_contra hn
      exact hd hn ((cuspConjugate_iff (g i) (g l)).mpr (pslConjugate_trans
        (pslConjugate_symm (hj i)) (he.symm ▸ hj l)))
    simpa using Fintype.card_le_of_injective j hInj
  · intro h
    let j : Fin n → Fin k := Fin.castLE h
    refine ⟨fun i => (P.generator (j i)).val, fun i => ⟨generator_primitive P (j i), P.parabolic (j i)⟩, ?_⟩
    intro i l hne he
    have hj : j i ≠ j l := fun hh => hne (Fin.ext (congrArg (fun t : Fin k => t.val) hh))
    exact P.distinct (j i) (j l) hj ((cuspConjugate_iff _ _).mp he)

theorem measurableSet_waistSide_hasExactCuspCount (k : ℕ) :
    MeasurableSet {p : WaistSideRoot | hasAtLeastCuspClasses (waistSideGroup p) k ∧
      ¬ hasAtLeastCuspClasses (waistSideGroup p) (k + 1)} :=
  ((measurableSet_hasAtLeastCuspClasses k).preimage measurable_waistSideGroup).inter
    ((measurableSet_hasAtLeastCuspClasses (k + 1)).preimage measurable_waistSideGroup).compl

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
