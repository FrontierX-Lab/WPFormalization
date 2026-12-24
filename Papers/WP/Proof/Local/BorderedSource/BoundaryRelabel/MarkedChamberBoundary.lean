import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberFunnel
import Papers.WP.Proof.Local.CoreMarking.Ends
import Papers.WP.Proof.Local.CoreCover.KleinCoreExterior
import Papers.WP.Proof.Geometry.ActualReflectionWordPingPong
import Papers.WP.Proof.Geometry.ActualCoreFunnelCylinder
import Papers.WP.Proof.Geometry.FinitelyGeneratedCore.CoreInvariance
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.CuspCount

/-! Recognize the same literal boundary cuffs after restricting
an actual mixed holonomy to the original marked chamber. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CoreCover
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.FGCore
open WP.V5.Task2.CriticalMoving.Joint (lift_action)
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates
open WP.Geometry.HyperbolicModel.ConvexDomain

private theorem original_axial_deck_word_remains_axial
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P L) (d : Deck R.val) (ha : IsAxial (d : PSL2)) :
    IsAxial (rho.val.hom d) := by
  let T := BorderedWP.markedImage rho
  have hn : rho.val.hom d ≠ 1 := by
    intro he
    apply axial_ne_one ha
    exact congrArg Subtype.val (rho.property.faithful (he.trans rho.val.hom.map_one.symm))
  by_contra h
  have hPar := (parabolic_iff_not_axial_of_deck T _ (show rho.val.hom d ∈ Deck T from ⟨d,rfl⟩)
    hn).mpr h
  obtain ⟨i,v,m,_,hm,he⟩ := (rho.property.cusps d).mp hPar
  exact parabolic_not_axial ((P.complete d).mpr ⟨i,v,m,hm,he⟩) ha

private theorem original_closed_cyclic_outside_halfplane
    (C : Set ℍ) (hC : GeodesicallyConvex C) (o : ℍ) (ho : o ∈ interior C)
    (A : SL(2,ℝ)) (hA : 2 < |Matrix.trace A.val|)
    (hAxis : range (conjugateAxis (conjugator A hA)) ⊆ frontier C) :
    ∃ J : Set ℝ, (J = Ici 0 ∨ J = Iic 0) ∧
      ∀ z ∈ interior C, (coordinates A hA z).1 ∉ J := by
  let P := conjugator A hA
  let w : BoundaryWall C := ⟨range (conjugateAxis P),⟨P,rfl,hAxis⟩⟩
  obtain ⟨s,hs,hOpen⟩ := wallOutside_coordinateSign C o ho w A hA rfl
  obtain ⟨J,hJ,hSign⟩ : ∃ J : Set ℝ, (J = Ici 0 ∨ J = Iic 0) ∧
      ∀ t : ℝ, t ∈ J ↔ 0 ≤ s * t := by
    rcases lt_or_gt_of_ne hs with hn | hp
    · refine ⟨Iic 0,Or.inr rfl,fun t => ?_⟩
      change t ≤ 0 ↔ 0 ≤ s * t
      constructor
      · exact fun h => mul_nonneg_of_nonpos_of_nonpos hn.le h
      · exact fun h => nonpos_of_mul_nonneg_right h hn
    · refine ⟨Ici 0,Or.inl rfl,fun t => ?_⟩
      change 0 ≤ t ↔ 0 ≤ s * t
      exact ⟨mul_nonneg hp.le,fun h => nonneg_of_mul_nonneg_right h hp⟩
  refine ⟨J,hJ,fun z hz hBad => ?_⟩
  have h : 0 ≤ s * (coordinates A hA z).1 := (hSign _).mp hBad
  rcases lt_or_eq_of_le h with hpos | hzero
  · exact (Set.disjoint_left.mp (wallOutside_disjoint_domain C hC o ho w))
      ((hOpen z).mpr hpos) (interior_subset hz)
  · have hr : (coordinates A hA z).1 = 0 := (mul_eq_zero.mp hzero.symm).resolve_left hs
    change (P⁻¹ • z).re / (P⁻¹ • z).im = 0 at hr
    have hRe := (div_eq_zero_iff.mp hr).resolve_right (P⁻¹ • z).im_ne_zero
    exact disjoint_interior_frontier.le_bot ⟨hz,hAxis ((frame_axis_iff P z).mpr hRe)⟩

/-- Every original positive chamber cuff is still an actual boundary
axis of the restricted representation, with the exact local peripheral
word supplied by the fixed original chamber marking. -/
theorem actual_markedChamber_restriction_boundary
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
    {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking S Γ P Q B) (hSub : Deck Γ ≤ Deck R.val)
    (hNonempty : (interior (coreDomain (Deck Γ))).Nonempty)
    {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P₀ L)
    (i : Fin k) :
    let r := restrictMarkedHolonomy (markedChamberDeckEmbedding (R := R) M hSub) rho.val
    let d := r.hom (P.generator (Fin.natAdd a i))
    IsAxial d ∧ axisSet d ⊆ frontier (coreDomain r.hom.range) := by
  let J := markedChamberDeckEmbedding (R := R) M hSub
  let r := restrictMarkedHolonomy J rho.val
  let K := r.hom.range
  let hd := restrictMarkedHolonomy_discrete J rho.val rho.property.discrete
  let ht := restrictMarkedHolonomy_torsionFree J rho.val rho.property.torsionFree
  let T := representationImage S r hd ht
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let : IsCancelSMul (Deck Γ) ℍ := native_free_of_torsionFree _ Γ.property.2
  let : DiscreteTopology (Deck T) := hd
  let l := classicalLift (Deck Γ) Γ.property.2
  let m := classicalLift (Deck T) ht
  let Y : Deck Γ →* Deck T := r.hom.rangeRestrict.comp M.equivalence.symm.toMonoidHom
  have hY (d : Deck Γ) : (Y d : PSL2) = rho.val.hom (Subgroup.inclusion hSub d) := by
    change rho.val.hom (Subgroup.inclusion hSub (M.equivalence (M.equivalence.symm d))) = _
    rw [MulEquiv.apply_symm_apply]
  let dOld := (B.axis i).deck
  let g := Y dOld
  let aOld := l.equivalence.symm dOld
  let bNew := m.equivalence.symm g
  let A : SL(2,ℝ) := aOld
  let B' : SL(2,ℝ) := bNew
  have hOldPSL : (QuotientGroup.mk A : PSL2) = (dOld : PSL2) :=
    (l.projects aOld).trans (congrArg Subtype.val (l.equivalence.apply_symm_apply dOld))
  have hNewPSL : (QuotientGroup.mk B' : PSL2) = (g : PSL2) :=
    (m.projects bNew).trans (congrArg Subtype.val (m.equivalence.apply_symm_apply g))
  have hOldAxial : IsAxial (dOld : PSL2) := ⟨(B.axis i).axis,(B.axis i).isometry,
    (B.axis i).period,(B.axis i).period_pos,(B.axis i).translates⟩
  have hAxial : IsAxial (g : PSL2) := hY dOld ▸
    original_axial_deck_word_remains_axial rho (Subgroup.inclusion hSub dOld) hOldAxial
  have hA : 2 < |Matrix.trace A.val| := (isAxial_mk_iff A).mp (hOldPSL.symm ▸ hOldAxial)
  have hB : 2 < |Matrix.trace B'.val| := (isAxial_mk_iff B').mp (hNewPSL.symm ▸ hAxial)
  have hAxis : axisSet (dOld : PSL2) = range (conjugateAxis (conjugator A hA)) := by
    apply axisSet_eq_range _ _ (isometry_conjugateAxis _) _ (translationLength_pos _ hA)
    intro t
    rw [← hOldPSL]
    exact hyperbolicAxis_translates A hA t
  obtain ⟨W,_,hW⟩ := rho.property.marking
  obtain ⟨o,ho⟩ := hNonempty
  obtain ⟨I,hI,hAvoid⟩ := original_closed_cyclic_outside_halfplane (coreDomain (Deck Γ))
    (coreDomain_convex _) o ho A hA (hAxis ▸ B.axisSet_frontier i)
  have hPower (v : ℤ) (z : ℍ) : W (A ^ v • z) = B' ^ v • W z := by
    change W ((((aOld ^ v : l.group) : SL(2,ℝ))) • z) =
      ((bNew ^ v : m.group) : SL(2,ℝ)) • W z
    rw [← lift_action Γ l (aOld ^ v) z,← lift_action T m (bNew ^ v) (W z),
      map_zpow,map_zpow,MulEquiv.apply_symm_apply,MulEquiv.apply_symm_apply]
    have hv := hW ((Subgroup.inclusion hSub dOld : Deck R.val) ^ v) z
    rw [map_zpow] at hv
    change W ((dOld : PSL2) ^ v • z) = (Y dOld : PSL2) ^ v • W z
    rw [hY]
    have hOld : (((Subgroup.inclusion hSub) dOld : Deck R.val) : PSL2) = (dOld : PSL2) := rfl
    simpa only [Subgroup.coe_zpow,hOld] using hv
  have hAway (q : K) : q • W o ∉ W '' {z : ℍ | (coordinates A hA z).1 ∈ I} := by
    obtain ⟨b,hb⟩ := q.property
    let a' := M.equivalence b
    have hWb : W ((a' : PSL2) • o) = (q : PSL2) • W o := by
      change rho.val.hom (J b) = (q : PSL2) at hb
      rw [← hb]
      exact hW (J b) o
    rintro ⟨z,hz,he⟩
    have hh : z = (a' : PSL2) • o := W.injective (he.trans hWb.symm)
    have hInside :=
      invariant_interior_smul l.group (coreDomain (Deck Γ)) (core_invariant (Deck Γ) l)
        (l.equivalence.symm a') o ho
    rw [← lift_action Γ l (l.equivalence.symm a') o,MulEquiv.apply_symm_apply] at hInside
    exact hAvoid _ (hh.symm ▸ hInside) hz
  have hFront : axisSet (g : PSL2) ⊆ frontier (coreDomain K) :=
    actual_chamber_axis_frontier_of_transported_outside_halfplane K m g A hA W (W o) hB hPower
      I hI hAway
  let p : Deck T := r.hom.rangeRestrict (P.generator (Fin.natAdd a i))
  have hYP : Y (M.equivalence (P.generator (Fin.natAdd a i))) = p := by
    change r.hom.rangeRestrict (M.equivalence.symm (M.equivalence (P.generator (Fin.natAdd a i)))) = _
    rw [MulEquiv.symm_apply_apply]
  have hLabel : pslConjugateOrInverse p g := by
    obtain ⟨v,hv | hv⟩ := M.boundary_labels i
    · exact ⟨Y v,Or.inl (by simpa only [map_mul,map_inv,hYP] using congrArg Y hv)⟩
    · exact ⟨Y v,Or.inr (by simpa only [map_mul,map_inv,hYP] using congrArg Y hv)⟩
  exact ⟨axial_of_conjugateOrInverse p g hLabel hAxial,
    frontier_of_conjugateOrInverse T p g hLabel hFront⟩

#print axioms actual_markedChamber_restriction_boundary

end WP.V5.BoundaryRelabelProposal
