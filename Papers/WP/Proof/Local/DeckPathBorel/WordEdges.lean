import Papers.WP.Proof.Local.DeckPathBorel.AllDeck
import Papers.WP.Proof.Local.WordGraphBorel.FiniteWords
import Papers.WP.Proof.Local.AxisIntersection.Axial

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types true
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.DeckPathBorel
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.AxisIntersection WP.V5.Local.WordGraphBorel

instance shortWordIndex_measurableSingleton (j : ℕ) :
    MeasurableSingletonClass (ShortWordIndex j) where
  measurableSet_singleton i := by
    cases i with
    | inl a =>
      simpa only [Set.image_singleton] using
        (measurableSet_inl_image.mpr (measurableSet_singleton a))
    | inr a =>
      simpa only [Set.image_singleton] using
        (measurableSet_inr_image.mpr (measurableSet_singleton a))

theorem measurable_shortWordAt_joint (j : ℕ) :
    Measurable (fun p : (Fin j → PSL2) × ShortWordIndex j => shortWordAt p.1 p.2) :=
  measurable_from_prod_countable_left fun i => (continuous_shortWordAt i).measurable

/-- Literal PSL conjugate-word axis intersection. Both source hyperbolic
filters are retained; Γ-membership is handled by deckEdge, not by a freely
chosen group map or an unrelated carrier field. -/
def wordAxisEdge (j : ℕ) (_p : SurfaceGroup × (Fin j → PSL2))
    (u v : ShortWordIndex j × PSL2) : Prop :=
  IsAxial (shortWordAt _p.2 u.1) ∧ IsAxial (shortWordAt _p.2 v.1) ∧
    (axisSet (u.2*shortWordAt _p.2 u.1*u.2⁻¹) ∩
      axisSet (v.2*shortWordAt _p.2 v.1*v.2⁻¹)).Nonempty

theorem measurableSet_wordAxisEdge (j : ℕ) :
    MeasurableSet {p : ((SurfaceGroup × (Fin j → PSL2)) × (ShortWordIndex j × PSL2)) ×
      (ShortWordIndex j × PSL2) | wordAxisEdge j p.1.1 p.1.2 p.2} := by
  let X := ((SurfaceGroup × (Fin j → PSL2)) × (ShortWordIndex j × PSL2)) × (ShortWordIndex j × PSL2)
  have hu : Measurable (fun p : X => shortWordAt p.1.1.2 p.1.2.1) :=
    (measurable_shortWordAt_joint j).comp
      (show Measurable (fun p : X => (p.1.1.2,p.1.2.1)) from by fun_prop)
  have hv : Measurable (fun p : X => shortWordAt p.1.1.2 p.2.1) :=
    (measurable_shortWordAt_joint j).comp
      (show Measurable (fun p : X => (p.1.1.2,p.2.1)) from by fun_prop)
  have hgu : Measurable (fun p : X => p.1.2.2) := by fun_prop
  have hgv : Measurable (fun p : X => p.2.2) := by fun_prop
  have hcu : Measurable (fun p : X => p.1.2.2*shortWordAt p.1.1.2 p.1.2.1*p.1.2.2⁻¹) :=
    (hgu.mul hu).mul hgu.inv
  have hcv : Measurable (fun p : X => p.2.2*shortWordAt p.1.1.2 p.2.1*p.2.2⁻¹) :=
    (hgv.mul hv).mul hgv.inv
  have hintersection : MeasurableSet {p : X |
      (axisSet (p.1.2.2*shortWordAt p.1.1.2 p.1.2.1*p.1.2.2⁻¹) ∩
        axisSet (p.2.2*shortWordAt p.1.1.2 p.2.1*p.2.2⁻¹)).Nonempty} := by
    change MeasurableSet ((fun p : X =>
      (p.1.2.2*shortWordAt p.1.1.2 p.1.2.1*p.1.2.2⁻¹,
        p.2.2*shortWordAt p.1.1.2 p.2.1*p.2.2⁻¹)) ⁻¹'
      {q : PSL2 × PSL2 | (axisSet q.1 ∩ axisSet q.2).Nonempty})
    exact measurableSet_axisIntersection.preimage (hcu.prodMk hcv)
  change MeasurableSet {p : X |
    IsAxial (shortWordAt p.1.1.2 p.1.2.1) ∧ IsAxial (shortWordAt p.1.1.2 p.2.1) ∧
      (axisSet (p.1.2.2*shortWordAt p.1.1.2 p.1.2.1*p.1.2.2⁻¹) ∩
        axisSet (p.2.2*shortWordAt p.1.1.2 p.2.1*p.2.2⁻¹)).Nonempty}
  exact (measurableSet_isAxial.preimage hu).inter
    ((measurableSet_isAxial.preimage hv).inter hintersection)

/-- The COMPLETE all-actual-deck finite-chain Borel test for the original
B union B² words, at a genuine active seed label. Every actual Γ quantifier
is retained; no measurable global spin/marking choice is introduced. This is
the path test itself, before the remaining component/full-support dictionary. -/
theorem measurableSet_all_basedWordAxisChains (j : ℕ) (i : ShortWordIndex j) :
    MeasurableSet {p : SurfaceGroup × (Fin j → PSL2) |
      IsAxial (shortWordAt p.2 i) ∧
      ∀ g : PSL2, g ∈ p.1.val.group →
        Relation.ReflTransGen (deckEdge Prod.fst (wordAxisEdge j) p) (i,1) (i,g)} := by
  have hw : Measurable (fun p : SurfaceGroup × (Fin j → PSL2) => shortWordAt p.2 i) :=
    (continuous_shortWordAt i).measurable.comp measurable_snd
  have hp := measurableSet_all_deck_paths Prod.fst measurable_fst (wordAxisEdge j)
    (measurableSet_wordAxisEdge j) (fun _ => (i,1)) measurable_const
    (fun p : (SurfaceGroup × (Fin j → PSL2)) × PSL2 => (i,p.2)) (by fun_prop)
  exact (measurableSet_isAxial.preimage hw).inter hp

end WP.V5.Local.DeckPathBorel
