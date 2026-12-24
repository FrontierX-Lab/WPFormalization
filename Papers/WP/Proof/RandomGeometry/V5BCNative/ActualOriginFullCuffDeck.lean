import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualStableLetterLengthProfile

/-! A whole physical twist at the original cuff is the fixed deck word
substitution from its literal Bass–Serre presentation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped MatrixGroups
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.Statements WP.V5.BoundaryRelabelProposal
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv)
open WP.V5.RootedHolonomy.PositiveFrame (project)

namespace WP.V5.Brownian.BC

private theorem actual_origin_full_axis_signed_translation {R : CofiniteSurfaceGroup}
    (ρ : Representation R) (a : Deck R.val) (Q : SL(2, ℝ))
    (hQ : NormalizesImageAxis ρ a Q) (forward : Bool) :
    let L := physicalLength (ρ.hom a)
    physicalAxisTranslation Q (if forward then L else -L) = ρ.hom (if forward then a else a⁻¹) := by
  intro L
  cases forward
  · simp only [Bool.false_eq_true,ite_false,map_inv]
    rw [hQ.2]
    change project (Q * diagonal (-L) * Q⁻¹) = (project (Q * diagonal L * Q⁻¹))⁻¹
    rw [←map_inv,←diagonal_inv]
    congr 1
    group
  · simpa only [ite_true] using hQ.2.symm

private theorem actual_origin_wall_commutes_with_cuff {R : CofiniteSurfaceGroup}
    {A : PSLAxis R.val} (S : CutSides A) (d : wallStabilizer A) : Commute A.deck d.val := by
  have hd : d.val ∈ Subgroup.zpowers A.deck := S.edgeCyclic ▸ d.property
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp hd
  rw [←hm]
  exact (Commute.refl A.deck).zpow_right m

private theorem actual_origin_full_cuff_side_hom {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) (j : Fin (pantsDimension g n))
    (forward : Bool) :
    ∃ T : Deck R.val →* Deck R.val, ∀ (ρ σ : MarkedRepresentation P),
      let L := physicalLength (ρ.val.hom (D.axis j).deck)
      PhysicalTwistRelation D j ρ σ (if forward then L else -L) →
      σ.val.hom = ρ.val.hom.comp T := by
  let A := D.axis j
  let S := D.sides j
  let a := A.deck
  let c := if forward then a else a⁻¹
  have hComm (d : wallStabilizer A) : Commute c d.val := by
    cases forward
    · exact (actual_origin_wall_commutes_with_cuff S d).inv_left
    · exact actual_origin_wall_commutes_with_cuff S d
  rcases D.presentation j with hSep | ⟨U,hNonsep⟩
  · let f := (componentStabilizer A S.left).subtype
    let h := (MulAut.conj c).toMonoidHom.comp (componentStabilizer A S.right).subtype
    have hCompat (d : wallStabilizer A) : f (edgeToLeft S d) = h (edgeToRight S d) := by
      change d.val = c*d.val*c⁻¹
      rw [(hComm d).eq,mul_inv_cancel_right]
    obtain ⟨T,hT,_⟩ := hSep.2 (Deck R.val) f h hCompat
    refine ⟨T,fun ρ σ => ?_⟩
    intro L hTw
    let t := if forward then L else -L
    obtain ⟨Q,hQ | hQ⟩ := hTw
    · have hActual : SeparatingTwistRelation S ρ.val σ.val Q t := hQ.2
      have hShift : physicalAxisTranslation Q t = ρ.val.hom c :=
        actual_origin_full_axis_signed_translation ρ.val a Q hActual.1 forward
      let l := ρ.val.hom.comp f
      let r := ρ.val.hom.comp h
      have hAt (d : wallStabilizer A) : l (edgeToLeft S d) = r (edgeToRight S d) :=
        congrArg ρ.val.hom (hCompat d)
      have hUnique := hSep.2 PSL2 l r hAt
      apply hUnique.unique
      · refine ⟨hActual.2.1,?_⟩
        intro v
        change σ.val.hom v.val = ρ.val.hom (c*v.val*c⁻¹)
        rw [hActual.2.2 v,hShift,map_mul,map_mul,map_inv]
      · constructor
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (f v)
          rw [hT.1 v]
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (h v)
          rw [hT.2 v]
    · obtain ⟨U,_,_⟩ := hQ
      exact (hSep.1 U.stableLetter U.sideImage).elim
  · let f := (componentStabilizer A S.left).subtype
    let b := c*U.stableLetter
    have hCompat (d : wallStabilizer A) :
        b⁻¹ * f (edgeToLeft S d) * b = f (edgeConjugateLeft U d) := by
      change (c*U.stableLetter)⁻¹*d.val*(c*U.stableLetter) = U.stableLetter⁻¹*d.val*U.stableLetter
      calc
        _ = U.stableLetter⁻¹*(c⁻¹*d.val*c)*U.stableLetter := by group
        _ = _ := by rw [(hComm d).inv_left.eq,mul_assoc d.val,inv_mul_cancel,mul_one]
    obtain ⟨T,hT,_⟩ := hNonsep (Deck R.val) f b hCompat
    refine ⟨T,fun ρ σ => ?_⟩
    intro L hTw
    let t := if forward then L else -L
    obtain ⟨Q,hQ | hQ⟩ := hTw
    · exact (hQ.1.1 U.stableLetter U.sideImage).elim
    · obtain ⟨V,_,hV⟩ := hQ
      have hActual : NonseparatingTwistRelation U ρ.val σ.val Q t :=
        nonseparatingTwistRelation_change_stableLetter V U ρ.val σ.val Q t hV
      have hShift : physicalAxisTranslation Q t = ρ.val.hom c :=
        actual_origin_full_axis_signed_translation ρ.val a Q hActual.1 forward
      let l := ρ.val.hom.comp f
      let b' := ρ.val.hom b
      have hAt (d : wallStabilizer A) :
          b'⁻¹ * l (edgeToLeft S d) * b' = l (edgeConjugateLeft U d) := by
        simpa only [b',l,MonoidHom.comp_apply,map_mul,map_inv] using congrArg ρ.val.hom (hCompat d)
      have hUnique := hNonsep PSL2 l b' hAt
      apply hUnique.unique
      · refine ⟨?_,hActual.2.1⟩
        rw [hActual.2.2,hShift]
        exact (map_mul ρ.val.hom c U.stableLetter).symm
      · constructor
        · change ρ.val.hom (T U.stableLetter) = ρ.val.hom b
          rw [hT.1]
        · intro v
          change ρ.val.hom (T v.val) = ρ.val.hom (f v)
          rw [hT.2 v]

/-- For every original cuff and each direction, one fixed original deck
substitution reads the whole physical twist on every marked holonomy. -/
theorem actual_origin_reference_full_cuff_deck_homs {R : CofiniteSurfaceGroup} {n g : ℕ}
    {P : PeripheralSystem R.val n} (D : ReferencePants R P g) :
    ∃ T : Fin (pantsDimension g n) → Bool → (Deck R.val →* Deck R.val),
      ∀ (j : Fin (pantsDimension g n)) (forward : Bool) (ρ σ : MarkedRepresentation P),
        let L := physicalLength (ρ.val.hom (D.axis j).deck)
        PhysicalTwistRelation D j ρ σ (if forward then L else -L) →
        σ.val.hom = ρ.val.hom.comp (T j forward) := by
  choose T hT using actual_origin_full_cuff_side_hom D
  exact ⟨T,hT⟩

end WP.V5.Brownian.BC
