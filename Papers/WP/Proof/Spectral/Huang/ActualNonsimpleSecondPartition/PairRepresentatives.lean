import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.PairTrace
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Local.BallBorel.WindowFiniteness
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

/-! A Borel once-per-class selector for the actual PSL deck group. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.DeckPathBorel WP.V5.Local.BallBorel WP.V5.Local.TupleIntegral
open WP.V5.ReindexedCut
open scoped UpperHalfPlane MatrixGroups

private def tieBreaker : PSL2 → ℝ :=
  (exists_measurableEmbedding_real PSL2).choose

private theorem tieBreaker_measurableEmbedding : MeasurableEmbedding tieBreaker :=
  (exists_measurableEmbedding_real PSL2).choose_spec

private def comesBefore (a b : PSL2) : Prop :=
  displacement a < displacement b ∨ displacement a = displacement b ∧ tieBreaker a < tieBreaker b

private theorem measurableSet_comesBefore {X : Type*} [MeasurableSpace X]
    (a b : X → PSL2) (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {x | comesBefore (a x) (b x)} := by
  have hm := continuous_displacement.measurable
  have hc := tieBreaker_measurableEmbedding.measurable
  exact (measurableSet_lt (hm.comp ha) (hm.comp hb)).union
    ((measurableSet_eq_fun (hm.comp ha) (hm.comp hb)).inter
      (measurableSet_lt (hc.comp ha) (hc.comp hb)))

/-- Pick one actual element of each conjugacy class up to inversion:
first minimize displacement in the locally finite deck group, then use
a fixed Borel encoding to break the finite ties. -/
def canonicalDeckRepresentative (Γ : SurfaceGroup) (a : PSL2) : Prop :=
  ∀ d ∈ Γ.val.group, ¬comesBefore (d*a*d⁻¹) a ∧ ¬comesBefore (d*a⁻¹*d⁻¹) a

private abbrev DeckParameter := SurfaceGroup × PSL2

private def earlierConjugateOrInverse : Set (DeckParameter × PSL2) :=
  {p | comesBefore (p.2*p.1.2*p.2⁻¹) p.1.2 ∨ comesBefore (p.2*p.1.2⁻¹*p.2⁻¹) p.1.2}

private theorem measurableSet_conjugateEarlier :
    MeasurableSet {p : DeckParameter × PSL2 | comesBefore (p.2*p.1.2*p.2⁻¹) p.1.2} := by
  have ha : Measurable (fun p : DeckParameter × PSL2 => p.1.2) := measurable_fst.snd
  have hd : Measurable (fun p : DeckParameter × PSL2 => p.2) := measurable_snd
  exact measurableSet_comesBefore _ _ ((hd.mul ha).mul hd.inv) ha

private theorem measurableSet_conjugateInverseEarlier :
    MeasurableSet {p : DeckParameter × PSL2 | comesBefore (p.2*p.1.2⁻¹*p.2⁻¹) p.1.2} := by
  have ha : Measurable (fun p : DeckParameter × PSL2 => p.1.2) := measurable_fst.snd
  have hd : Measurable (fun p : DeckParameter × PSL2 => p.2) := measurable_snd
  exact measurableSet_comesBefore _ _ ((hd.mul ha.inv).mul hd.inv) ha

private theorem measurableSet_earlierConjugateOrInverse :
    MeasurableSet earlierConjugateOrInverse :=
  measurableSet_conjugateEarlier.union measurableSet_conjugateInverseEarlier

private theorem earlierConjugateOrInverse_compl :
    {p : DeckParameter | canonicalDeckRepresentative p.1 p.2} =
      {p : DeckParameter | ∃ d : PSL2, d ∈ p.1.val.group ∧ (p,d) ∈ earlierConjugateOrInverse}ᶜ := by
  ext p
  change (∀ d ∈ p.1.val.group, _) ↔
    ¬ ∃ d : PSL2, d ∈ p.1.val.group ∧ (p,d) ∈ earlierConjugateOrInverse
  constructor
  · intro hRep
    rintro ⟨g,hg,hh⟩
    exact hh.elim (hRep g hg).1 (hRep g hg).2
  · intro hn g hg
    exact ⟨fun h => hn ⟨g,hg,Or.inl h⟩,fun h => hn ⟨g,hg,Or.inr h⟩⟩

theorem measurableSet_canonicalDeckRepresentative :
    MeasurableSet {p : SurfaceGroup × PSL2 | canonicalDeckRepresentative p.1 p.2} := by
  rw [earlierConjugateOrInverse_compl]
  exact (measurableSet_exists_deck (Prod.fst : DeckParameter → SurfaceGroup) measurable_fst _
    measurableSet_earlierConjugateOrInverse).compl

private theorem canonical_iff_no_earlier {Γ : SurfaceGroup} (a : Deck Γ) :
    canonicalDeckRepresentative Γ a ↔
      ∀ b : Deck Γ, pslConjugateOrInverse a b → ¬comesBefore b a := by
  constructor
  · intro h b hb
    obtain ⟨c,hc|hc⟩ := hb
    · subst b
      exact (h c c.property).1
    · subst b
      exact (h c c.property).2
  · intro h d hd
    let c : Deck Γ := ⟨d,hd⟩
    exact ⟨h (c*a*c⁻¹) ⟨c,Or.inl rfl⟩, h (c*a⁻¹*c⁻¹) ⟨c,Or.inr rfl⟩⟩

theorem canonicalDeckRepresentative_unique {Γ : SurfaceGroup} (a b : Deck Γ)
    (hab : pslConjugateOrInverse a b) (ha : canonicalDeckRepresentative Γ a)
    (hb : canonicalDeckRepresentative Γ b) : a = b := by
  have h₀ := (canonical_iff_no_earlier a).mp ha b hab
  have h₁ := (canonical_iff_no_earlier b).mp hb a (pslConjugate_symm hab)
  have he : displacement (a : PSL2) = displacement (b : PSL2) :=
    le_antisymm (le_of_not_gt (fun h => h₀ (Or.inl h))) (le_of_not_gt (fun h => h₁ (Or.inl h)))
  apply Subtype.ext
  apply tieBreaker_measurableEmbedding.injective
  exact le_antisymm (le_of_not_gt (fun h => h₀ (Or.inr ⟨he.symm,h⟩)))
    (le_of_not_gt (fun h => h₁ (Or.inr ⟨he,h⟩)))

theorem exists_canonicalDeckRepresentative {Γ : SurfaceGroup} (a : Deck Γ) :
    ∃ b : Deck Γ, pslConjugateOrInverse a b ∧ canonicalDeckRepresentative Γ b := by
  let E : Set (Deck Γ) := {b | pslConjugateOrInverse a b ∧ displacement b ≤ displacement a}
  have hE : E.Finite := by
    have h := (finite_group_inter_window Γ.val.group (displacement a)).preimage
      (f := fun b : Deck Γ => (b : PSL2)) Subtype.val_injective.injOn
    exact h.subset (fun b hb => ⟨b.property,hb.2⟩)
  have hA : a ∈ E := ⟨⟨1,Or.inl (by simp)⟩,le_rfl⟩
  obtain ⟨b,hb,hmin⟩ := Set.exists_min_image E (fun b => displacement (b : PSL2)) hE ⟨a,hA⟩
  let F : Set (Deck Γ) := {c ∈ E | displacement c = displacement b}
  have hF : F.Finite := hE.subset (fun c hc => hc.1)
  obtain ⟨c,hc,hTie⟩ := Set.exists_min_image F (fun c => tieBreaker (c : PSL2)) hF ⟨b,hb,rfl⟩
  refine ⟨c,hc.1.1,(canonical_iff_no_earlier c).mpr ?_⟩
  intro d hd hBefore
  have hda := pslConjugate_trans hc.1.1 hd
  rcases hBefore with hlt | ⟨he,hcode⟩
  · have hdE : d ∈ E := ⟨hda,hlt.le.trans hc.1.2⟩
    exact hlt.not_ge (hc.2.trans_le (hmin d hdE))
  · have hdF : d ∈ F := ⟨⟨hda,he.le.trans hc.1.2⟩,he.trans hc.2⟩
    exact hcode.not_ge (hTie d hdF)

end WP.V5.NSSecond
