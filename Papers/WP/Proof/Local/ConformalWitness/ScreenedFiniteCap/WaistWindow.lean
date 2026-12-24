import Papers.WP.Proof.Local.BallBorel.WholePrimitiveBound
import Papers.WP.Proof.Geometry.HyperbolicPrimitiveClasses
import Papers.WP.Proof.Geometry.HyperbolicBoundedDeckElements
import Papers.WP.Proof.Geometry.CoherentSL.Lift

/-! The actual waist-to-primitive-window bound in (X.1). The original
unoriented classes use the same subgroup and quotient as the local ball. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Statements WP.V5.Local.BallBorel
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.External.HyperbolicPacking

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]

/-- Actual primitive waists of length at most `L` meeting the closed ball
of radius `R` at the represented root. The class is unoriented. -/
def nearbyPrimitiveWaists (R L : ℝ) : Set (Classes.Primitive l.group) :=
  {c | Classes.length l.group c≤L ∧
    ∃ t : ℝ,quotientDistance Γ (root Γ) (projection Γ ((Classes.representative l.group c).axis t))≤R}

/-- Anchor the same waist at a shortest lift of an actual point near the
root. Its ambient primitive holonomy is in the exact window `2R+L`. -/
theorem actual_waist_holonomy_in_window (C : QuotientClassicalGeometry) (R L : ℝ)
    (c : Classes.Primitive l.group) (hc : c∈nearbyPrimitiveWaists Γ l R L) :
    ∃ b : l.group,
      let δ := (deckEquiv l.group).symm (Classes.representative l.group c).deck
      ((l.equivalence (b*δ*b⁻¹) : Deck Γ) : PSL2)∈primitiveWindow Γ.val.group (2*R+L) := by
  let u := Classes.representative l.group c
  let δ := (deckEquiv l.group).symm u.deck
  obtain ⟨hL,t,ht⟩ := hc
  obtain ⟨z,hZ,hR⟩ := exists_cover_ball_lift C Γ R (projection Γ (u.axis t)) ht
  obtain ⟨d,hd⟩ := (projection_eq_iff Γ (u.axis t) z).mp hZ.symm
  let b := l.equivalence.symm d
  let γ := b*δ*b⁻¹
  let a : PSL2 := l.equivalence γ
  have hB : (b : SL(2,ℝ)) • u.axis t=z := by
    have h := WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l b (u.axis t)
    change (d : PSL2) • u.axis t = z at hd
    have hh : (b : SL(2,ℝ)) • u.axis t=(d : PSL2) • u.axis t := by
      simpa only [b,MulEquiv.apply_symm_apply] using h.symm
    exact hh.trans hd
  have hδ (r : ℝ) : (δ : SL(2,ℝ)) • u.axis r=u.axis (r+u.period) := by
    have h := u.translates r
    have hDeck : u.deck=deckEquiv l.group δ := ((deckEquiv l.group).apply_symm_apply u.deck).symm
    rw [hDeck,deckEquiv_apply] at h
    exact h
  have hTrans : a • z=(b : SL(2,ℝ)) • u.axis (t+u.period) := by
    rw [←hB,WP.V5.Stage1.CoherentLift.lift_action (Deck Γ) l γ]
    simp only [γ,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul,hδ]
  have hPrimδ : ∀ d : l.group,∀ m : ℕ,2 ≤ m → d^m ≠ δ := by
    intro d m hm h
    apply u.primitive (deckEquiv l.group d) m hm
    rw [←map_pow,h]
    exact (deckEquiv l.group).apply_symm_apply u.deck
  have hPrim := WP.Geometry.HyperbolicModel.FreeLoops.primitive_of_conjugate b δ hPrimδ
  refine ⟨b,⟨⟨(l.equivalence γ).property,?_,?_⟩,?_⟩⟩
  · change a≠1
    intro hOne
    apply hPrim 1 2 (by decide)
    rw [one_pow]
    apply l.equivalence.injective
    rw [map_one]
    apply Subtype.ext
    change (1 : PSL2)=a
    exact hOne.symm
  · intro a' ha' m hm hEq
    have he : l.equivalence (l.equivalence.symm ⟨a',ha'⟩ ^ m) = l.equivalence γ := by
      rw [map_pow,MulEquiv.apply_symm_apply]
      exact Subtype.ext hEq
    exact hPrim (l.equivalence.symm ⟨a',ha'⟩) m hm (l.equivalence.injective he)
  · change dist UpperHalfPlane.I (a • UpperHalfPlane.I)≤2*R+L
    have he : dist z (a • z)=u.period := by
      rw [hTrans,←hB,dist_smul,u.isometry.dist_eq,Real.dist_eq]
      rw [show t-(t+u.period) = -u.period by ring,abs_neg,abs_of_pos u.period_pos]
    have hLast : dist (a • z) (a • UpperHalfPlane.I)≤R := by
      rw [dist_smul,dist_comm]
      exact hR
    have hTri₁ := dist_triangle UpperHalfPlane.I z (a • UpperHalfPlane.I)
    have hTri₂ := dist_triangle z (a • z) (a • UpperHalfPlane.I)
    change u.period≤L at hL
    linarith

/-- The original primitive-window constant is uniform over the actual
rooted surfaces. Both orientations of a holonomy may appear in the window,
but each unoriented waist is counted only once. -/
theorem actual_nearby_primitive_waists_card_bound
    (C : QuotientClassicalGeometry) (R L : ℝ) (hR : 0≤R) (hL : 0≤L) :
    ∃ M : ℕ, ∀ (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ],
      (nearbyPrimitiveWaists Γ l R L).Finite ∧ (nearbyPrimitiveWaists Γ l R L).ncard≤M := by
  obtain ⟨M,hM⟩ := rootedPrimitiveBoundTarget.1 (2*R+L) (by positivity)
  refine ⟨M,fun Γ l hfree=>?_⟩
  let : IsCancelSMul l.group ℍ := hfree
  let S := nearbyPrimitiveWaists Γ l R L
  let Q := primitiveWindow Γ.val.group (2*R+L)
  have hQ := hM Γ.val.group Γ.property.1 Γ.property.2
  have hB (c : S) := actual_waist_holonomy_in_window Γ l C R L c.val c.property
  let δ (c : S) := (deckEquiv l.group).symm (Classes.representative l.group c.val).deck
  let b (c : S) := (hB c).choose
  let a (c : S) : Q := ⟨l.equivalence (b c*δ c*(b c)⁻¹),(hB c).choose_spec⟩
  have hInj : Function.Injective a := by
    intro c d he
    have hEq : b c*δ c*(b c)⁻¹=b d*δ d*(b d)⁻¹ :=
      l.equivalence.injective (Subtype.ext (congrArg (fun a : Q=>a.val) he))
    apply Subtype.ext
    rw [←Classes.class_representative l.group c.val,←Classes.class_representative l.group d.val,
      Classes.class_eq_iff]
    use deckEquiv l.group ((b d)⁻¹*b c)
    left
    have hConj : δ d = ((b d)⁻¹*b c)*δ c*((b d)⁻¹*b c)⁻¹ := by
      calc
        _ = (b d)⁻¹*(b d*δ d*(b d)⁻¹)*b d := by group
        _ = _ := by rw [←hEq]; group
    have h := congrArg (deckEquiv l.group) hConj
    simpa only [δ,map_mul,map_inv,MulEquiv.apply_symm_apply] using h
  let : Finite Q := hQ.1.to_subtype
  let : Finite S := Finite.of_injective a hInj
  refine ⟨Set.toFinite S,?_⟩
  calc
    S.ncard = Nat.card S := (Nat.card_coe_set_eq S).symm
    _ ≤ Nat.card Q := Nat.card_le_card_of_injective a hInj
    _ = Q.ncard := Nat.card_coe_set_eq Q
    _ ≤ M := hQ.2

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
