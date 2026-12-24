import Papers.WP.Proof.Tight.JointCuspShortest
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCornerLoopStraightening

/-! Transport simple classes and their filled words along a change of labels. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspTransfer
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected PrunedWeights

open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier
open WP.External.ShortLoopStraighteningGeometry
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial.Classification
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

variable {R T : CofiniteSurfaceGroup} {n m : ℕ} {P : PeripheralSystem R.val n}
  {Q : PeripheralSystem T.val m} {f : Equiv.Perm (Fin n)}

lemma conjugate (h : Deck R.val →* Deck T.val) {a b : Deck R.val}
    (he : pslConjugateOrInverse a b) : pslConjugateOrInverse (h a) (h b) := by
  obtain ⟨c, hc|hc⟩ := he
  · exact ⟨h c, Or.inl (by rw [hc, map_mul, map_mul, map_inv])⟩
  · exact ⟨h c, Or.inr (by rw [hc, map_mul, map_mul, map_inv, map_inv])⟩

def send (h : Deck R.val →* Deck T.val) :
    ReferenceUnorientedWord R → ReferenceUnorientedWord T :=
  Quot.lift (fun a => referenceUnorientedWord (h a)) (fun _ _ e => Quot.sound (conjugate h e))

lemma send_mk (h : Deck R.val →* Deck T.val) (a : Deck R.val) :
    send h (referenceUnorientedWord a) = referenceUnorientedWord (h a) := rfl

lemma descend (h : Deck R.val →* Deck T.val) (p q : ℕ)
    (hfree : ∀ i, p ≤ i.val → word Q q (h (P.generator i)) = word Q q 1)
    {a b : ReferenceUnorientedWord R}
    (he : CuspDefect.projection P p a = CuspDefect.projection P p b) :
    CuspDefect.projection Q q (send h a) = CuspDefect.projection Q q (send h b) := by
  have hk : Subgroup.normalClosure (CuspDefect.freeSet P p) ≤
      (Subgroup.normalClosure (CuspDefect.freeSet Q q)).comap h := by
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨i, hi, rfl⟩
    exact (word_one Q q _).mp (hfree i hi)
  have hr (u v : Deck R.val) (e : CuspDefect.relation P p u v) :
      word Q q (h u) = word Q q (h v) := by
    rcases e with e | e
    · exact Quot.sound (Or.inl (conjugate h e))
    have h' : h (u * v⁻¹) ∈ Subgroup.normalClosure (CuspDefect.freeSet Q q) := hk e
    rw [map_mul, map_inv] at h'
    exact Quot.sound (Or.inr h')
  let H := Quot.lift (fun d => word Q q (h d)) hr
  have ht (w : ReferenceUnorientedWord R) :
      CuspDefect.projection Q q (send h w) = H (CuspDefect.projection P p w) := by
    induction w using Quot.ind with
    | _ d => rfl
  rw [ht, ht, he]

lemma axial (a : PeripheralRelabelling P f) (x : PSLAxis R.val) :
    IsAxial (a.deck x.deck : PSL2) := by
  have hx : IsAxial (x.deck : PSL2) := ⟨x.axis, x.isometry, x.period, x.period_pos, x.translates⟩
  have hn : (a.deck x.deck : PSL2) ≠ 1 := by
    intro he
    have hd := a.deck.injective ((Subtype.ext he).trans a.deck.map_one.symm)
    exact axial_ne_one hx (congrArg Subtype.val hd)
  by_contra h
  have hp := (parabolic_iff_not_axial_of_deck R.val _ (a.deck x.deck).property hn).mpr h
  obtain ⟨j, d, k, hk, he⟩ := (P.complete _).mp hp
  have he' := congrArg a.deck.symm he
  rw [a.deck.symm_apply_apply, map_mul, map_mul, map_inv, map_zpow] at he'
  apply parabolic_not_axial _ hx
  apply (P.complete _).mpr
  obtain ⟨b, hb|hb⟩ := (a.symm P).peripheral j
  · change a.deck.symm (P.generator j) = _ at hb
    refine ⟨f.symm j, a.deck.symm d * b, k, hk, ?_⟩
    rw [he', hb, conj_zpow]
    group
  · change a.deck.symm (P.generator j) = _ at hb
    refine ⟨f.symm j, a.deck.symm d * b, -k, neg_ne_zero.mpr hk, ?_⟩
    rw [he', hb, conj_zpow, inv_zpow, zpow_neg]
    group

set_option maxHeartbeats 1100000 in
-- Straighten the relabelled lift on the original cofinite reference itself.
lemma simple (a : PeripheralRelabelling P f) (x : ActualSimpleOriginalCurve R.val) :
    ∃ y : ActualSimpleOriginalCurve R.val, y.val.deck = a.deck x.val.deck := by
  let l := classicalLift (Deck R.val) R.val.property.2
  let _ : DiscreteTopology l.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let _ : IsCancelSMul l.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let e := a.deck
  let W := a.lift
  have hW (d : Deck R.val) (z : ℍ) : W (d • z) = e d • W z := a.lift_equivariant d z
  let E := (markedOrbitHomeomorph e W hW).trans (liftHomeomorph R.val l).symm
  let F : C(unitInterval, ℍ) := ⟨fun t => x.val.axis ((t : ℝ) * x.val.period),
    x.val.isometry.continuous.comp (continuous_subtype_val.mul continuous_const)⟩
  have hEnd : F 1 = x.val.deck • F 0 := by
    change x.val.axis ((1 : ℝ) * x.val.period) =
      (x.val.deck : PSL2) • x.val.axis ((0 : ℝ) * x.val.period)
    simpa only [one_mul, zero_mul, zero_add] using (x.val.translates 0).symm
  let z : ClosedLoop (WP.Geometry.HyperbolicModel.OrbitSurface l.group) :=
    { map := ⟨fun t => E (projection R.val (F t)),
        E.continuous.comp ((continuous_projection R.val).comp F.continuous)⟩
      closed := congrArg E ((projection_eq_iff R.val _ _).mpr ⟨x.val.deck, hEnd.symm⟩) }
  have hz : z.Simple := by
    intro s hs t ht hst
    apply Subtype.ext
    apply mul_right_cancel₀ x.val.period_pos.ne'
    exact x.property ⟨mul_nonneg s.property.1 x.val.period_pos.le,
      by simpa using mul_lt_mul_of_pos_right (show (s : ℝ) < 1 from hs.2) x.val.period_pos⟩
      ⟨mul_nonneg t.property.1 x.val.period_pos.le,
      by simpa using mul_lt_mul_of_pos_right (show (t : ℝ) < 1 from ht.2) x.val.period_pos⟩
      (E.injective hst)
  let F' : C(unitInterval, ℍ) := ⟨W ∘ F, W.continuous.comp F.continuous⟩
  let d := l.equivalence.symm (e x.val.deck)
  have hd : l.equivalence d = e x.val.deck := MulEquiv.apply_symm_apply _ _
  have hF (t : unitInterval) :
      WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (F' t) = z.map t := by
    apply (liftHomeomorph R.val l).injective
    exact ((liftHomeomorph R.val l).apply_symm_apply
      (markedOrbitHomeomorph e W hW (projection R.val (F t)))).symm
  have hEnd' : F' 1 = (d : SL(2, ℝ)) • F' 0 := by
    change W (F 1) = (d : SL(2, ℝ)) • W (F 0)
    rw [hEnd, hW, ← lift_action R.val l, hd]
    rfl
  have hAx : 2 < |Matrix.trace (d : SL(2, ℝ)).val| :=
    (isAxial_mk_iff _).mp ((l.projects d).symm ▸
      (show IsAxial (l.equivalence d : PSL2) by rw [hd]; exact axial a x.val))
  obtain ⟨y, _, hy, _⟩ := actual_simple_primitive_axis_with_original_loop_period
    l z hz F' hF d hEnd' hAx
  exact ⟨y, hy.trans hd⟩

lemma peripheral (a : PeripheralRelabelling P f) (i : Fin n) :
    send a.deck.toMonoidHom (boundary P i).val = (boundary P (f i)).val :=
  Quot.sound (pslConjugateOrInverse_equivalence.symm (a.peripheral i))

def move (a : PeripheralRelabelling P f) (c : Cycle P) : Cycle P :=
  ⟨send a.deck.toMonoidHom c.val, by
    rcases c.property with ⟨i, he⟩|⟨x, he, hx⟩
    · refine Or.inl ⟨f i, ?_⟩
      rw [← he]
      exact (peripheral a i).symm
    · obtain ⟨y, hy⟩ := simple a ⟨x, hx⟩
      refine Or.inr ⟨y.val, ?_, y.property⟩
      rw [← he, send_mk, hy]
      rfl⟩

lemma move_peripheral (a : PeripheralRelabelling P f) (i : Fin n) :
    move a (boundary P i) = boundary P (f i) := Subtype.ext (peripheral a i)

lemma back (a : PeripheralRelabelling P f) (c : Cycle P) :
    move (a.symm P) (move a c) = c := by
  apply Subtype.ext
  obtain ⟨u, hu⟩ := Quot.exists_rep c.val
  change send a.deck.symm.toMonoidHom (send a.deck.toMonoidHom c.val) = c.val
  rw [← show referenceUnorientedWord u = c.val from hu, send_mk, send_mk]
  exact congrArg referenceUnorientedWord (a.deck.symm_apply_apply u)

lemma interior (a : PeripheralRelabelling P f) (c : Cycle P) (hc : ¬ ∃ i, boundary P i = c) :
    ¬ ∃ i, boundary P i = move a c := by
  rintro ⟨i, hi⟩
  exact hc ⟨f.symm i, by rw [← move_peripheral (a.symm P), hi, back]⟩

lemma length (a : PeripheralRelabelling P f) {A : Fin n → ℝ}
    (ρ : MarkedRepresentation P A) (c : Cycle P) :
    cycleLength (toMarkedClass (a.move P A ρ)) c = cycleLength (toMarkedClass ρ) (move a c) := by
  by_cases h : ∃ i, boundary P i = c
  · obtain ⟨i, rfl⟩ := h
    rw [move_peripheral, boundary_length, boundary_length]
    rfl
  rw [cycleLength_interior _ _ h, cycleLength_interior _ _ (interior a c h)]
  obtain ⟨u, hu⟩ := Quot.exists_rep c.val
  change referenceWordLength _ c.val = referenceWordLength ρ (send a.deck.toMonoidHom c.val)
  rw [← show referenceUnorientedWord u = c.val from hu, send_mk]
  rfl

end WP.V5.GenuineChildCut.CuspTransfer
end
