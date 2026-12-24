import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RelativeSeparatingTwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledSignedProducts

/-! Reciprocal physical length derivatives survive an arbitrary based
relative marking of the replacement cuff, including either side exchange. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

private theorem separating_side_readout
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {D : ReferencePants R P g} {i : Fin (pantsDimension g n)}
    {rho tau : BorderedWP.MarkedRepresentation P L} {t : ℝ}
    (hTwist : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ Q : SL(2,ℝ), SeparatingTwistRelation (D.sides i) rho.val tau.val Q t := by
  obtain ⟨Q,h | ⟨S,_,h⟩⟩ := hTwist
  · exact ⟨Q,h.2⟩
  · exact ⟨Q,cut_side_readout_of_nonseparatingTwistRelation S rho.val tau.val Q t h⟩

private theorem inverse_based_primitive {R : SurfaceGroup} (e : MulAut (Deck R))
    (a b : Deck R) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (h : e a = b^s) : e.symm b = a^s := by
  rcases hs with rfl | rfl
  · rw [zpow_one] at h ⊢
    rw [←h,e.symm_apply_apply]
  · rw [zpow_neg_one] at h ⊢
    rw [←inv_inv b,←h,map_inv,e.symm_apply_apply]

/-- Pull back the target physical twist to the exact chosen replacement
lift. A shift of marked representative is a global PSL conjugation,
so every length readout is the literal inverse marked-chart length. -/
theorem original_bordered_pullback_relative_separating_twist_conjugate
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ)
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (D.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).left else (D.sides i).right))
    (rho : BorderedWP.MarkedRepresentation P L)
    (tau : BorderedWP.MarkedRepresentation P (L ∘ σ))
    (t : ℝ) (hTw : BorderedWP.PhysicalTwistRelation D i (r.move P L rho) tau t) :
    ∃ (Q : SL(2,ℝ)) (W : Representation R),
      SeparatingTwistRelation V rho.val W Q (if flip then -((s : ℝ)*t) else (s : ℝ)*t) ∧
      RepresentationConjugate (r.backMove P L tau).val W := by
  obtain ⟨Q,hQ⟩ := separating_side_readout hTw
  obtain ⟨U,d,hU⟩ := relative_separating_physical_twist_transport (D.sides i) V r.deck.symm s hs
    (inverse_based_primitive r.deck _ _ s hs hAxis) flip hLeft hRight (r.move P L rho).val tau.val Q t hQ
  have hRho :
      (⟨(r.move P L rho).val.hom.comp r.deck.symm.toMonoidHom⟩ : Representation R) = rho.val := by
    have he : (r.move P L rho).val.hom.comp r.deck.symm.toMonoidHom = rho.val.hom := by
      ext v
      change rho.val.hom (r.deck (r.deck.symm v)) = rho.val.hom v
      rw [r.deck.apply_symm_apply]
    exact (congrArg Representation.mk he).trans (by cases rho.val; rfl)
  let W : Representation R := ⟨(MulAut.conj d).toMonoidHom.comp (r.backMove P L tau).val.hom⟩
  refine ⟨U,W,?_,?_⟩
  · change SeparatingTwistRelation V
      ⟨(r.move P L rho).val.hom.comp r.deck.symm.toMonoidHom⟩ W U _ at hU
    rwa [hRho] at hU
  · refine ⟨d⁻¹,fun v => ?_⟩
    change d*(r.backMove P L tau).val.hom v*d⁻¹ =
      (d⁻¹)⁻¹*(r.backMove P L tau).val.hom v*d⁻¹
    rw [inv_inv]

/-- Pull back the target physical twist to the exact chosen replacement
lift. A shift of marked representative is a global PSL conjugation,
so every length readout is the literal inverse marked-chart length. -/
theorem original_bordered_pullback_relative_separating_twist
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)} (r : PeripheralRelabelling P σ)
    (D : ReferencePants R P g) (i : Fin (pantsDimension g n))
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (D.axis i).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (D.axis i)
        (if flip then (D.sides i).left else (D.sides i).right))
    (rho : BorderedWP.MarkedRepresentation P L)
    (tau : BorderedWP.MarkedRepresentation P (L ∘ σ))
    (t : ℝ) (hTw : BorderedWP.PhysicalTwistRelation D i (r.move P L rho) tau t) :
    ∃ (Q : SL(2,ℝ)) (W : Representation R),
      SeparatingTwistRelation V rho.val W Q (if flip then -((s : ℝ)*t) else (s : ℝ)*t) ∧
      ∀ v : Deck R.val, physicalLength (W.hom v) = physicalLength ((r.backMove P L tau).val.hom v) := by
  obtain ⟨Q,W,hW,c,hConj⟩ := original_bordered_pullback_relative_separating_twist_conjugate
    r D i b V s hs hAxis flip hLeft hRight rho tau t hTw
  refine ⟨Q,W,hW,fun v => ?_⟩
  rw [hConj]
  simpa only [inv_inv] using physicalLength_conjugate ((r.backMove P L tau).val.hom v) c⁻¹

/-- The genuinely measured signed reciprocal derivatives are independent
of which relative oriented marking realizes the replacement waist. -/
theorem original_bordered_relative_crossed_length_absolute_reciprocity
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (D E : ReferencePants R P g)
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P L)
    (b : PSLAxis R.val) (V : CutSides b) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hAxis : r.deck (E.axis j).deck = b.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      r.deck.symm v ∈ componentStabilizer (E.axis j)
        (if flip then (E.sides j).right else (E.sides j).left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      r.deck.symm v ∈ componentStabilizer (E.axis j)
        (if flip then (E.sides j).left else (E.sides j).right))
    (x y z : Deck R.val)
    (hxy : x*y = (D.axis i).deck ∨ x*y = (D.axis i).deck⁻¹)
    (hyz : y*z = b.deck ∨ y*z = b.deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer (D.axis i) (D.sides i).left ∧
      z ∈ componentStabilizer (D.axis i) (D.sides i).right) ∨
      (y ∈ componentStabilizer (D.axis i) (D.sides i).right ∧
        z ∈ componentStabilizer (D.axis i) (D.sides i).left))
    (hSidesB : (y ∈ componentStabilizer b V.left ∧ x ∈ componentStabilizer b V.right) ∨
      (y ∈ componentStabilizer b V.right ∧ x ∈ componentStabilizer b V.left)) :
    let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    let p := C₀.chart (BorderedWP.toMarkedClass rho)
    ∃ d₀ d₁ : ℝ,
      HasDerivAt (fun t : ℝ => (T (borderedFNTwistCoordinate i p t)).val.1 j) d₀ 0 ∧
      HasDerivAt (fun t : ℝ => (T.symm (borderedFNTwistCoordinate j (T p) t)).val.1 i) d₁ 0 ∧
      |d₀| = |d₁| := by
  classical
  let sign : ℝ := if flip then -(s : ℝ) else (s : ℝ)
  have hSign : sign = 1 ∨ sign = -1 := by
    rcases hs with he | he <;> cases h : flip <;> simp [sign,he,h]
  have hTime (t : ℝ) : (if flip then -((s : ℝ)*(sign*t)) else (s : ℝ)*(sign*t)) = t := by
    have h : (if flip then -((s : ℝ)*(sign*t)) else (s : ℝ)*(sign*t)) = sign * (sign*t) := by
      simp only [sign,ite_mul,neg_mul]
    rw [h]
    rcases hSign with hS | hS <;> rw [hS] <;> ring
  let rho' := r.move P L rho
  choose tau₀ hTau₀ _ using (fun t : ℝ => C₀.physicalTwists rho i t)
  choose tau₁ hTau₁ _ using (fun t : ℝ => C₁.physicalTwists rho' j t)
  have hPull (t : ℝ) := original_bordered_pullback_relative_separating_twist r E j b V s hs
    hAxis flip hLeft hRight rho (tau₁ (sign*t)) (sign*t) (hTau₁ (sign*t))
  choose Q w hw hLen using hPull
  have hS₀ (t : ℝ) : ∃ A : SL(2,ℝ), SeparatingTwistRelation (D.sides i) rho.val (tau₀ t).val A t :=
    separating_side_readout (hTau₀ t)
  have hS₁ (t : ℝ) : ∃ A : SL(2,ℝ), SeparatingTwistRelation V rho.val (w t) A t :=
    ⟨Q t,by have h := hw t; rwa [hTime t] at h⟩
  obtain ⟨P₀,hP₀⟩ := hS₀ 0
  obtain ⟨P₁,hP₁⟩ := hS₁ 0
  obtain ⟨d₀,d₁,hd₀,hd₁,hAbs⟩ := actual_four_holed_signed_period_twist_length_absolute_reciprocity
    (D.sides i) V rho.val (fun t => (tau₀ t).val) w P₀ P₁
    hP₀.1 hP₁.1 hS₀ hS₁ x y z hxy hyz hSidesA hSidesB
  let T := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
  let p := C₀.chart (BorderedWP.toMarkedClass rho)
  let q := C₁.chart (BorderedWP.toMarkedClass rho')
  have hT : T p = q := by
    change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass rho)))) = q
    rw [C₀.chart.symm_apply_apply]
    rfl
  have hChart₀ (t : ℝ) : (T (borderedFNTwistCoordinate i p t)).val.1 j =
      physicalLength ((tau₀ t).val.hom b.deck) := by
    have hp : C₀.chart (BorderedWP.toMarkedClass (tau₀ t)) = borderedFNTwistCoordinate i p t :=
      Subtype.ext (C₀.actualTwist _ _ _ _ (hTau₀ t))
    rw [←hp]
    change (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm
      (C₀.chart (BorderedWP.toMarkedClass (tau₀ t)))))).val.1 j = _
    rw [C₀.chart.symm_apply_apply]
    have hl := C₁.actualLength (r.move P L (tau₀ t)) j
    change _ = physicalLength ((tau₀ t).val.hom (r.deck (E.axis j).deck)) at hl
    rw [hAxis] at hl
    rcases hs with he | he
    · rwa [he,zpow_one] at hl
    · rwa [he,zpow_neg_one,map_inv,WP.V5.Local.CoreMarking.physicalLength_inv] at hl
  have hChart₁ (t : ℝ) : (T.symm (borderedFNTwistCoordinate j q (sign*t))).val.1 i =
      physicalLength ((w t).hom (D.axis i).deck) := by
    have hq : C₁.chart (BorderedWP.toMarkedClass (tau₁ (sign*t))) =
      borderedFNTwistCoordinate j q (sign*t) :=
      Subtype.ext (C₁.actualTwist _ _ _ _ (hTau₁ (sign*t)))
    rw [←hq]
    change (C₀.chart ((r.markedHomeomorph P L).symm (C₁.chart.symm
      (C₁.chart (BorderedWP.toMarkedClass (tau₁ (sign*t))))))).val.1 i = _
    rw [C₁.chart.symm_apply_apply,hLen]
    exact C₀.actualLength (r.backMove P L (tau₁ (sign*t))) i
  rw [←funext hChart₀] at hd₀
  rw [←funext hChart₁] at hd₁
  rw [←hT] at hd₁
  rcases hSign with he | he
  · rw [he] at hd₁
    exact ⟨d₀,d₁,hd₀,by simpa only [one_mul] using hd₁,hAbs⟩
  · rw [he] at hd₁
    have hd := actual_physical_derivative_of_negative_parameter hd₁
    refine ⟨d₀,-d₁,hd₀,?_,?_⟩
    · simpa only [neg_one_mul,neg_neg] using hd
    · rwa [abs_neg]

#print axioms original_bordered_pullback_relative_separating_twist_conjugate
#print axioms original_bordered_pullback_relative_separating_twist
#print axioms original_bordered_relative_crossed_length_absolute_reciprocity

end WP.V5.BoundaryRelabelProposal
