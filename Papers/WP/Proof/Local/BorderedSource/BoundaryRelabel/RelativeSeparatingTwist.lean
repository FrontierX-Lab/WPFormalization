import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.BorderedRelabelCoordinateFibre
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Geometry.FrameOrientation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAbsoluteReciprocity

/-! The signed physical separating twist respects the exact based
relative cuff marking, including exchange of the two original shores. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.Local.CoreMarking (physicalLength_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (quarterTurn_frameTranslation)
open WP.V5.RootedHolonomy.PositiveFrame (project)

/-- The original separating presentation determines a physical
holonomy from its two incident subgroup homomorphisms. -/
theorem separating_hom_eq_of_same_side_values
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} (U : CutSides a)
    (hU : SeparatingPresentation.{0} U) (f g : Deck R.val →* PSL2)
    (h₀ : ∀ v : componentStabilizer a U.left, f v.val = g v.val)
    (h₁ : ∀ v : componentStabilizer a U.right, f v.val = g v.val) : f = g := by
  let f₀ := f.comp (componentStabilizer a U.left).subtype
  let f₁ := f.comp (componentStabilizer a U.right).subtype
  obtain ⟨q,_,hOnly⟩ := hU.2 PSL2 f₀ f₁ (fun _ => rfl)
  exact (hOnly f ⟨fun _ => rfl,fun _ => rfl⟩).trans
    (hOnly g ⟨fun v => (h₀ v).symm,fun v => (h₁ v).symm⟩).symm

/-- The normalized physical translation along a transported primitive
changes sign precisely when that primitive is inverted. -/
theorem transported_axis_signed_normalization
    {R S : CofiniteSurfaceGroup} {a : PSLAxis R.val} {b : PSLAxis S.val}
    (e : Deck S.val →* Deck R.val)
    (rho : Representation R) (P : SL(2,ℝ)) (hP : NormalizesImageAxis rho a.deck P)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (he : e b.deck = a.deck^s) :
    ∃ Q : SL(2,ℝ),
      NormalizesImageAxis (⟨rho.hom.comp e⟩ : Representation S) b.deck Q ∧
        ∀ t : ℝ, physicalAxisTranslation Q ((s : ℝ)*t) = physicalAxisTranslation P t := by
  have hQuarter (t : ℝ) : physicalAxisTranslation (P*quarterTurn) t =
      (physicalAxisTranslation P t)⁻¹ := by
    change project ((P*quarterTurn)*diagonal t*(P*quarterTurn)⁻¹) =
      (project (P*diagonal t*P⁻¹))⁻¹
    rw [quarterTurn_frameTranslation,map_inv]
  rcases hs with rfl | rfl
  · rw [zpow_one] at he
    refine ⟨P,?_,fun t => ?_⟩
    · change 0 < physicalLength (rho.hom (e b.deck)) ∧
        rho.hom (e b.deck) = physicalAxisTranslation P (physicalLength (rho.hom (e b.deck)))
      rw [he]
      exact hP
    · simp only [Int.cast_one,one_mul]
  · rw [zpow_neg_one] at he
    refine ⟨P*quarterTurn,?_,fun t => ?_⟩
    · change 0 < physicalLength (rho.hom (e b.deck)) ∧
        rho.hom (e b.deck) = physicalAxisTranslation (P*quarterTurn) (physicalLength (rho.hom (e b.deck)))
      rw [he,map_inv,physicalLength_inv,hQuarter]
      exact ⟨hP.1,congrArg Inv.inv hP.2⟩
    · rw [Int.cast_neg,Int.cast_one,neg_one_mul,hQuarter,twist_negative_parameter,inv_inv]

/-- The actual based relabelling transfers the physical separating
deformation of its source, with an explicit global conjugator if it
exchanges the two complementary shores. -/
theorem relative_separating_physical_twist_restrict
    {R S : CofiniteSurfaceGroup} {a : PSLAxis R.val} {b : PSLAxis S.val}
    (U : CutSides a) (V : CutSides b) (e : Deck S.val →* Deck R.val) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e b.deck = a.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      e v ∈ componentStabilizer a (if flip then U.right else U.left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      e v ∈ componentStabilizer a (if flip then U.left else U.right))
    (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (hTwist : SeparatingTwistRelation U rho tau P t) :
    let rho' : Representation S := ⟨rho.hom.comp e⟩
    let tau' : Representation S := ⟨tau.hom.comp e⟩
    ∃ (Q : SL(2,ℝ)) (d : PSL2),
      SeparatingTwistRelation V rho'
        ⟨(MulAut.conj d).toMonoidHom.comp tau'.hom⟩ Q
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  obtain ⟨Q,hQ,hTime⟩ := transported_axis_signed_normalization e rho P hTwist.1 s hs he
  let T := physicalAxisTranslation P t
  cases flip
  · refine ⟨Q,1,hQ,?_,?_⟩
    · intro v
      change 1*tau.hom (e v.val)*1⁻¹ = rho.hom (e v.val)
      simp only [one_mul,inv_one,mul_one]
      exact hTwist.2.1 ⟨e v.val,hLeft v.val v.property⟩
    · intro v
      change 1*tau.hom (e v.val)*1⁻¹ = physicalAxisTranslation Q ((s : ℝ)*t) *
        rho.hom (e v.val) * (physicalAxisTranslation Q ((s : ℝ)*t))⁻¹
      simp only [one_mul,inv_one,mul_one,hTime]
      exact hTwist.2.2 ⟨e v.val,hRight v.val v.property⟩
  · refine ⟨Q,T⁻¹,hQ,?_,?_⟩
    · intro v
      change T⁻¹*tau.hom (e v.val)*(T⁻¹)⁻¹ = rho.hom (e v.val)
      rw [show tau.hom (e v.val) = T * rho.hom (e v.val) * T⁻¹ from
        hTwist.2.2 ⟨e v.val,hLeft v.val v.property⟩]
      group
    · intro v
      change T⁻¹*tau.hom (e v.val)*(T⁻¹)⁻¹ = physicalAxisTranslation Q (-((s : ℝ)*t)) *
        rho.hom (e v.val) * (physicalAxisTranslation Q (-((s : ℝ)*t)))⁻¹
      rw [twist_negative_parameter,hTime]
      rw [show tau.hom (e v.val) = rho.hom (e v.val) from hTwist.2.1 ⟨e v.val,hRight v.val v.property⟩]

/-- A based geometric automorphism transports the same separating
physical twist, with its primitive and shore signs retained. -/
theorem relative_separating_physical_twist_transport
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} (U : CutSides a) (V : CutSides b)
    (e : MulAut (Deck R.val)) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : e b.deck = a.deck^s) (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer b V.left,
      e v ∈ componentStabilizer a (if flip then U.right else U.left))
    (hRight : ∀ v ∈ componentStabilizer b V.right,
      e v ∈ componentStabilizer a (if flip then U.left else U.right))
    (rho tau : Representation R) (P : SL(2,ℝ)) (t : ℝ)
    (hTwist : SeparatingTwistRelation U rho tau P t) :
    let rho' : Representation R := ⟨rho.hom.comp e.toMonoidHom⟩
    let tau' : Representation R := ⟨tau.hom.comp e.toMonoidHom⟩
    ∃ (Q : SL(2,ℝ)) (d : PSL2),
      SeparatingTwistRelation V rho'
        ⟨(MulAut.conj d).toMonoidHom.comp tau'.hom⟩ Q
        (if flip then -((s : ℝ)*t) else (s : ℝ)*t) :=
  relative_separating_physical_twist_restrict U V e.toMonoidHom s hs he flip hLeft hRight rho tau P t hTwist

/-- The exact FN coordinate change intertwines the two literal physical
separating twist flows after normalizing their relative based marking. -/
theorem original_bordered_relative_separating_twist_covariance
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (C₀ : BorderedWP.ClassicalFNCoordinates D L)
    (C₁ : BorderedWP.ClassicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hD : SeparatingPresentation.{0} (D.sides i)) (hE : SeparatingPresentation.{0} (E.sides j))
    (s : ℤ) (hs : s = 1 ∨ s = -1) (hAxis : r.deck (E.axis j).deck = (D.axis i).deck^s)
    (flip : Bool)
    (hLeft : ∀ v ∈ componentStabilizer (E.axis j) (E.sides j).left,
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).right else (D.sides i).left))
    (hRight : ∀ v ∈ componentStabilizer (E.axis j) (E.sides j).right,
      r.deck v ∈ componentStabilizer (D.axis i) (if flip then (D.sides i).left else (D.sides i).right))
    (p : PositiveFNDomain g n) (t : ℝ) :
    let H := (C₀.chart.symm.trans (r.markedHomeomorph P L)).trans C₁.chart
    H (borderedFNTwistCoordinate i p t) =
      borderedFNTwistCoordinate j (H p) (if flip then -((s : ℝ)*t) else (s : ℝ)*t) := by
  let t' := if flip then -((s : ℝ)*t) else (s : ℝ)*t
  obtain ⟨rho,hRho⟩ := Quot.exists_rep (C₀.chart.symm p)
  have hP : C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    change BorderedWP.toMarkedClass rho = _ at hRho
    rw [hRho,C₀.chart.apply_symm_apply]
  obtain ⟨tau,hTau,_⟩ := C₀.physicalTwists rho i t
  have hOld : C₀.chart (BorderedWP.toMarkedClass tau) = borderedFNTwistCoordinate i p t := by
    apply Subtype.ext
    rw [C₀.actualTwist rho tau _ _ hTau,hP]
    rfl
  obtain ⟨A,hTauA | hBad⟩ := hTau
  swap
  · obtain ⟨U,_,_⟩ := hBad
    exact (hD.1 U.stableLetter U.sideImage).elim
  obtain ⟨B,d,hMoved⟩ := relative_separating_physical_twist_transport (D.sides i) (E.sides j)
    r.deck s hs hAxis flip hLeft hRight rho.val tau.val A t hTauA.2
  obtain ⟨eta,hEta,_⟩ := C₁.physicalTwists (r.move P L rho) j t'
  have hNew : C₁.chart (BorderedWP.toMarkedClass eta) =
      borderedFNTwistCoordinate j (C₁.chart (BorderedWP.toMarkedClass (r.move P L rho))) t' :=
    Subtype.ext (C₁.actualTwist _ _ _ _ hEta)
  obtain ⟨Q,hEtaQ | hBad⟩ := hEta
  swap
  · obtain ⟨V,_,_⟩ := hBad
    exact (hE.1 V.stableLetter V.sideImage).elim
  have hEqFrame : physicalAxisTranslation Q t' = physicalAxisTranslation B t' :=
    actual_twist_translation_eq_of_normalizations Q B _ hEtaQ.2.1.1
      (hEtaQ.2.1.2.symm.trans hMoved.1.2) t'
  have hComp : eta.val.hom = (MulAut.conj d).toMonoidHom.comp (r.move P L tau).val.hom :=
    separating_hom_eq_of_same_side_values (E.sides j) hE _ _
      (fun v => (hEtaQ.2.2.1 v).trans (hMoved.2.1 v).symm)
      (fun v => by rw [hEtaQ.2.2.2 v,hEqFrame]; exact (hMoved.2.2 v).symm)
  have hRel : BorderedWP.toMarkedClass (r.move P L tau) = BorderedWP.toMarkedClass eta := by
    apply Quot.sound
    refine ⟨d⁻¹,fun b => ?_⟩
    rw [hComp]
    change d*(r.move P L tau).val.hom b*d⁻¹ = (d⁻¹)⁻¹*(r.move P L tau).val.hom b*d⁻¹
    rw [inv_inv]
  change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm (borderedFNTwistCoordinate i p t))) =
    borderedFNTwistCoordinate j (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))) t'
  rw [← hOld,← hP,C₀.chart.symm_apply_apply,C₀.chart.symm_apply_apply]
  change C₁.chart (BorderedWP.toMarkedClass (r.move P L tau)) = _
  rw [hRel]
  exact hNew

#print axioms separating_hom_eq_of_same_side_values
#print axioms relative_separating_physical_twist_restrict
#print axioms relative_separating_physical_twist_transport
#print axioms original_bordered_relative_separating_twist_covariance

end WP.V5.BoundaryRelabelProposal
