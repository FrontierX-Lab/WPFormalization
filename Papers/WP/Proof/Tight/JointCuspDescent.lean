import Papers.WP.Proof.Tight.JointCuspAxisTest

/-! A shortest violating axis at any marking, simultaneously for all protected ends. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.GenuineChildCut.CuspDescent

open WP WP.External WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking WP.V5.Local.FN WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.BasedCarrier
open WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.Local.CoreEndsDictionary
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : BorderedWP.MarkedRepresentation P L)

open WP.V5.BoundaryRelabelProposal WP.V5.Local.BorderedWP
open CuspAxisTest Protected CuspDefect PrunedWeights

lemma axial (a : PSLAxis R.val) : IsAxial (ρ.val.hom a.deck) := by
  have href : IsAxial (a.deck : PSL2) :=
    ⟨a.axis, a.isometry, a.period, a.period_pos, a.translates⟩
  have hne : ρ.val.hom a.deck ≠ 1 := by
    intro h
    have he := ρ.property.faithful (h.trans ρ.val.hom.map_one.symm)
    exact axial_ne_one href (congrArg Subtype.val he)
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck (BorderedWP.markedImage ρ) _
    (show ρ.val.hom a.deck ∈ ρ.val.hom.range from ⟨a.deck, rfl⟩) hne).mpr h
  obtain ⟨i, b, m, _, hm, he⟩ := (ρ.property.cusps a.deck).mp hp
  exact parabolic_not_axial ((P.complete a.deck).mpr ⟨i,b,m,hm,he⟩) href

lemma marked (x : ActualSimpleOriginalCurve R.val) :
    ∃ y : PSLAxis (BorderedWP.markedImage ρ), y.period = len ρ x := by
  let a := x.val
  let e := markedReferenceDeckEquiv ρ
  obtain ⟨f, hf, t, ht, hm⟩ := axial ρ a
  let y : PSLAxis (BorderedWP.markedImage ρ) := {
    deck := e a.deck
    axis := f
    isometry := hf
    period := t
    period_pos := ht
    translates := hm
    primitive := fun b m h h' => a.primitive (e.symm b) m h (by
      rw [← map_pow, h', MulEquiv.symm_apply_apply]) }
  exact ⟨y, psl_period_eq_translationLength _ f hf t ht hm⟩

theorem finite (A : ℝ) :
    Set.Finite {r | ∃ x : ActualSimpleOriginalCurve R.val, len ρ x = r ∧ r ≤ A} := by
  classical
  let Γ := BorderedWP.markedImage ρ
  let l := surfaceLift Γ
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree (Deck Γ) Γ.property.2
  let : DiscreteTopology l.group := lift_discrete (Deck Γ) l
  let : IsCancelSMul l.group ℍ := lift_free (Deck Γ) l
  let C := CoreCover.coreDomain (Deck Γ)
  have hInterior : (interior C).Nonempty := ρ.property.core_interior_nonempty
  have hGeo := CoreCover.coreDomain_locallyGeodesicBoundary_of_nonempty_interior
    (Deck Γ) hInterior
  have hArea : OrbitSurface.area l.group (imageDomain l.group C) ≠ ⊤ :=
    (FiniteCutPantsModel.lifted_core_area_eq Γ l).symm.trans_ne ρ.property.core_finite
  obtain ⟨o, ho⟩ := hInterior
  let short := CoreCatalogue.shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
    (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
    hGeo o ho hArea A
  have hShort (q : Classes.Primitive l.group) : q ∈ short ↔ Classes.length l.group q ≤ A :=
    CoreCatalogue.mem_shortClasses l.group C (FGCore.core_invariant (Deck Γ) l)
      (CoreCover.coreDomain_closed (Deck Γ)) (CoreCover.coreDomain_convex (Deck Γ))
      hGeo o ho hArea A q
  apply (short.finite_toSet.image (Classes.length l.group)).subset
  rintro r ⟨x, rfl, h⟩
  obtain ⟨y, hy⟩ := marked ρ x
  have ht := (Classes.period_class l.group (axisToNative Γ l y)).trans hy
  exact ⟨_, (hShort _).mpr (ht.trans_le h), ht⟩

theorem shortest (H : ActualSimpleOriginalCurve R.val → Prop) (h : ∃ x, H x) :
    ∃ x, H x ∧ ∀ y, H y → len ρ x ≤ len ρ y := by
  classical
  obtain ⟨a, ha⟩ := h
  let S := {r | ∃ x, H x ∧ len ρ x = r ∧ r ≤ len ρ a}
  have hf : S.Finite := (finite ρ (len ρ a)).subset (by
    rintro r ⟨x, _, h, h'⟩
    exact ⟨x, h, h'⟩)
  have hm : hf.toFinset.Nonempty :=
    ⟨len ρ a, hf.mem_toFinset.mpr ⟨a, ha, rfl, le_rfl⟩⟩
  obtain ⟨r, hr, he⟩ := Finset.exists_min_image hf.toFinset id hm
  obtain ⟨x, hx, rfl, hx'⟩ := hf.mem_toFinset.mp hr
  refine ⟨x, hx, fun y hy => ?_⟩
  rcases le_total (len ρ y) (len ρ a) with ht | ht
  · exact he _ (hf.mem_toFinset.mpr ⟨y, hy, rfl, ht⟩)
  exact hx'.trans ht

section Critical
variable {g p k : ℕ} {Q : PeripheralSystem R.val (p + (k + 1))}
  (A : Fin p → ℝ) (i : Fin p) (t : ℝ)

local notation "A₀" => Fin.append A (fun _ : Fin (k + 1) => (0 : ℝ))
local notation "a₀" j:max => Fin.castAdd (k + 1) j
variable (σ : MarkedRepresentation Q (Fin.append A (fun _ : Fin (k + 1) => 0)))

def Violation (x : ActualSimpleOriginalCurve R.val) : Prop :=
  (∃ j : Fin p, word Q p x.val.deck = word Q p (Q.generator (a₀ j)) ∧
    len σ x ≤ A j ∧ (j ≠ i ∨ len σ x < t)) ∨
  (word Q (p + 1) x.val.deck = word Q (p + 1) (Q.generator (a₀ i)) ∧ len σ x ≤ A i)

theorem minimum (hs : Stable g p) (D : ReferencePants R Q g)
    (h : ∀ x, ¬ Violation A i t σ x) : Minimum A t σ := by
  constructor
  · intro j
    induction j using Fin.addCases with
    | right j => simp only [Fin.append_right, lt_self_iff_false, false_implies]
    | left j =>
      intro _ c he hl
      have he' := projection_mono Q (Nat.le_succ p) he
      by_cases hc : ∃ u, boundary Q u = c
      · obtain ⟨u, rfl⟩ := hc
        have hu := distinct_protected Q (actualWPPeripheral g p hs) D (actualWPPants g p hs)
          j u ((projection_eq_capped Q _ _).mp he')
        rw [hu]
      obtain ⟨x, rfl⟩ := represent c hc
      rw [Fin.append_left, length_eq] at hl
      by_cases hj : j = i
      · subst j
        exact (h x (Or.inr ⟨he, hl⟩)).elim
      exact (h x (Or.inl ⟨j, he', hl, Or.inl hj⟩)).elim
  intro j x he hl
  exact le_of_not_gt fun ht => h x (Or.inl ⟨j, he, hl, Or.inr ht⟩)

theorem critical (hs : Stable g p) (D : ReferencePants R Q g)
    (h : ¬ Minimum A t σ) (i₀ : Fin p) :
    ∃ x, Violation A i₀ t σ x ∧ ∀ y, Violation A i₀ t σ y → len σ x ≤ len σ y := by
  apply shortest
  by_contra! hn
  exact h (minimum A i₀ t σ hs D hn)

end Critical
end WP.V5.GenuineChildCut.CuspDescent
end
