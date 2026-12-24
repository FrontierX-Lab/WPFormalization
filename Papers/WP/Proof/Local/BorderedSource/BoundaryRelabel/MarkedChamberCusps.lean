import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedChamberRestriction
import Papers.WP.Proof.Local.CoreMarking.Ends
import Papers.WP.Proof.Local.ParabolicCut.CutRepresentatives
import Papers.WP.Proof.Local.CuspLabels.Axial

/-! The original cusp labels on a marked chamber detect precisely
the parabolics of the restricted actual holonomy. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.CoreMarking WP.V5.Local.CuspLabels
open WP.V5.Local.ParabolicCut (psl_zpow_smul_axis)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

private theorem markedChamber_axial_zpow {g : PSL2} (h : IsAxial g) (m : ℤ) (hm : m ≠ 0) :
    IsAxial (g ^ m) := by
  obtain ⟨a,ha,T,hT,hShift⟩ := h
  have hShiftM := psl_zpow_smul_axis g a T hShift m
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · have hmR : (m : ℝ) < 0 := by exact_mod_cast hneg
    let b (t : ℝ) := a (-t)
    have hIso : Isometry b := ha.comp (isometry_neg : Isometry fun t : ℝ => -t)
    refine ⟨b,hIso,-((m : ℝ)*T),neg_pos.mpr (mul_neg_of_neg_of_pos hmR hT),fun t => ?_⟩
    change g ^ m • a (-t) = a (-(t + -((m : ℝ)*T)))
    rw [hShiftM]
    congr 1
    ring
  · have hmR : 0 < (m : ℝ) := by exact_mod_cast hpos
    exact ⟨a,ha,(m : ℝ)*T,mul_pos hmR hT,hShiftM⟩

private theorem powerClass_preserved_by_inclusion
    {A B : Type} [Group A] [Group B] (f : A →* B) {p b : A} (h : PowerClass p b) :
    PowerClass (f p) (f b) := by
  obtain ⟨d,m,hm,he⟩ := h
  exact ⟨f d,m,hm,by simpa only [map_mul,map_inv,map_zpow] using congrArg f he⟩

private theorem actual_parabolic_has_original_cusp_word
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P L) (b : Deck R.val)
    (hb : IsParabolicPSL (rho.val.hom b)) : IsParabolicPSL (b : PSL2) := by
  obtain ⟨i,d,m,_,hm,he⟩ := (rho.property.cusps b).mp hb
  exact (P.complete b).mpr ⟨i,d,m,hm,he⟩

private theorem original_conjugate_power_is_parabolic_iff_zero_label
    {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (rho : BorderedWP.MarkedRepresentation P L) (i : Fin n) (b : Deck R.val)
    (hPower : PowerClass (P.generator i) b) :
    IsParabolicPSL (rho.val.hom b) ↔ L i = 0 := by
  obtain ⟨d,m,hm,he⟩ := hPower
  constructor
  · intro hPar
    by_contra hNonzero
    have hPos := lt_of_le_of_ne (rho.property.nonnegative i) (Ne.symm hNonzero)
    apply parabolic_not_axial hPar
    rw [he,map_mul,map_mul,map_zpow,map_inv]
    exact isAxial_conjugate (markedChamber_axial_zpow (rho.property.boundary_axial i hPos) m hm) _
  · exact fun hi => (rho.property.cusps b).mpr ⟨i,d,m,hi,hm,he⟩

/-- For the original native chamber inclusion, its originally cuspidal
labels stay parabolic exactly at the zero ambient labels. Every other
local deck word remains nonparabolic. -/
theorem actual_markedChamber_restriction_cusps
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup} {a k n : ℕ}
    {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a} {B : BoundarySystem Γ k}
    (M : CoreMarking S Γ P Q B) (hSub : Deck Γ ≤ Deck R.val)
    {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P₀ L)
    (label : Fin a → Fin n)
    (hLabel : ∀ i, pslConjugateOrInverse (P₀.generator (label i))
      (markedChamberDeckEmbedding (R := R) M hSub (P.generator (Fin.castAdd k i))))
    (b : Deck S.val) :
    IsParabolicPSL ((restrictMarkedHolonomy (markedChamberDeckEmbedding (R := R) M hSub)
      rho.val).hom b) ↔
      ∃ i : Fin a, L (label i) = 0 ∧ PowerClass (P.generator (Fin.castAdd k i)) b := by
  let J := markedChamberDeckEmbedding (R := R) M hSub
  change IsParabolicPSL (rho.val.hom (J b)) ↔ _
  have hMap (i : Fin a) (h : PowerClass (P.generator (Fin.castAdd k i)) b) :
      PowerClass (P₀.generator (label i)) (J b) :=
    (powerClass_of_conjugateOrInverse _ _ _ (hLabel i)).mp
      (powerClass_preserved_by_inclusion J h)
  constructor
  · intro h
    have hOrig : IsParabolicPSL (M.representation.hom b) :=
      actual_parabolic_has_original_cusp_word rho (J b) h
    obtain ⟨i,hi⟩ := (M.cusp_classification b).mp hOrig
    exact ⟨i,(original_conjugate_power_is_parabolic_iff_zero_label rho _ _ (hMap i hi)).mp h,hi⟩
  · rintro ⟨i,hi,h⟩
    exact (original_conjugate_power_is_parabolic_iff_zero_label rho _ _ (hMap i h)).mpr hi

#print axioms actual_markedChamber_restriction_cusps

end WP.V5.BoundaryRelabelProposal
