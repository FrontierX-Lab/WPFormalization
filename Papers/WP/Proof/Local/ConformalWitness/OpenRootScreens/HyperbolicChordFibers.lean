import Papers.WP.Proof.Local.ConformalWitness.OpenRootScreens.CyclicChordFibers
import Mathlib.Algebra.Group.Semiconj.Basic

noncomputable section
open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.OpenRootScreens

open WP.V5.Local WP.V5.Local.Representation
open WP.V5.Local.ConformalWitness.ChordGerms
open WP.Geometry.HyperbolicDirichlet WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.Uniqueness

/-- Equality of actual conjugate actions propagates through ALL signed powers
by the genuine action homomorphisms, including negative powers. -/
theorem diagonal_conjugacy_zpow (a : PSL2) (Q : SL(2, ℝ)) (L : ℝ)
    (hQ : ∀ z : ℍ, Q⁻¹ • (a • z) = diagonal L • (Q⁻¹ • z)) (n : ℤ) (z : ℍ) :
    Q⁻¹ • (a ^ n • z) = diagonal L ^ n • (Q⁻¹ • z) := by
  let A : Equiv.Perm ℍ := MulAction.toPermHom PSL2 ℍ a
  let B : Equiv.Perm ℍ := MulAction.toPermHom SL(2, ℝ) ℍ (diagonal L)
  let E : Equiv.Perm ℍ := MulAction.toPermHom SL(2, ℝ) ℍ Q⁻¹
  have hs : SemiconjBy E A B := by
    apply Equiv.ext
    intro w
    exact hQ w
  have hh := hs.zpow_right n
  dsimp only [A, B, E] at hh
  rw [← map_zpow, ← map_zpow] at hh
  exact congrArg (fun f : Equiv.Perm ℍ => f z) hh

/-- A genuine hyperbolic positive-period endpoint has no unintended power
contact on its original based Klein chord at ANY actual root. This includes
the two adjacent coincident-axis intervals without a transversality claim. -/
theorem positive_axis_chord_power_fibers (a : PSL2) (c : ℝ → ℍ) (hc : Isometry c)
    (P : ℝ) (hp : 0 < P) (ht : ∀ r : ℝ, a • c r = c (r + P))
    (x : ℍ) (s t : unitInterval) (n : ℤ)
    (he : a ^ n • kleinSegment x (a • x) s = kleinSegment x (a • x) t) :
    s = t ∨ (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective a
  have hact (z : ℍ) : A • z = a • z := by rw [← hA]; rfl
  have htrans (r : ℝ) : A • c r = c (r + P) := (hact _).trans (ht r)
  have hhyper := hyperbolic_of_positive_axis A c hc P hp htrans
  let Q := conjugator A hhyper
  let L := traceLength A
  have hL : 0 < L := traceLength_pos A hhyper
  have hx : x ≠ a • x := by
    intro hx
    have hb := period_le_displacement A c hc P hp htrans x
    rw [hact, ← hx, dist_self] at hb
    exact (not_le_of_gt hp) hb
  have hQ (z : ℍ) : Q⁻¹ • (a • z) = diagonal L • (Q⁻¹ • z) := by
    have hh := Deformation.action_via_conjugator A hhyper (Q⁻¹ • z)
    have hh' : a • z = Q • (diagonal L • (Q⁻¹ • z)) := by
      simpa only [Q, L, smul_inv_smul, hact] using hh
    have H := congrArg (fun w : ℍ => Q⁻¹ • w) hh'
    simpa only [inv_smul_smul] using H
  let B : PSL2 := QuotientGroup.mk Q⁻¹
  have hB (z : ℍ) : B • z = Q⁻¹ • z := rfl
  let y := Q⁻¹ • x
  have hrange : (fun z : ℍ => Q⁻¹ • z) '' range (kleinSegment x (a • x)) =
      range (kleinSegment y (diagonal L • y)) := by
    have h := chord_image_smul B x (a • x)
    simpa only [hB, hQ] using h
  obtain ⟨s', hs'⟩ := hrange.subset ⟨kleinSegment x (a • x) s, mem_range_self s, rfl⟩
  obtain ⟨t', ht'⟩ := hrange.subset ⟨kleinSegment x (a • x) t, mem_range_self t, rfl⟩
  have hcontact : diagonal L ^ n • kleinSegment y (diagonal L • y) s' =
      kleinSegment y (diagonal L • y) t' := by
    rw [hs', ht', ← diagonal_conjugacy_zpow a Q L hQ n]
    exact congrArg (fun z : ℍ => Q⁻¹ • z) he
  have hend0 (r i : unitInterval)
      (hi : kleinSegment y (diagonal L • y) i = Q⁻¹ • kleinSegment x (a • x) r)
      (h : i = 0) : r = 0 := by
    apply chord_injective hx
    refine Eq.trans ?_ (kleinSegment_zero x (a • x)).symm
    apply (isometry_smul ℍ Q⁻¹).injective
    exact hi.symm.trans ((congrArg (kleinSegment y (diagonal L • y)) h).trans
      (kleinSegment_zero y (diagonal L • y)))
  have hend1 (r i : unitInterval)
      (hi : kleinSegment y (diagonal L • y) i = Q⁻¹ • kleinSegment x (a • x) r)
      (h : i = 1) : r = 1 := by
    apply chord_injective hx
    refine Eq.trans ?_ (kleinSegment_one x (a • x)).symm
    apply (isometry_smul ℍ Q⁻¹).injective
    exact hi.symm.trans ((congrArg (kleinSegment y (diagonal L • y)) h).trans
      ((kleinSegment_one y (diagonal L • y)).trans (hQ x).symm))
  rcases diagonal_chord_power_fibers L hL y s' t' n hcontact with h | h | h
  · left
    apply chord_injective hx
    apply (isometry_smul ℍ Q⁻¹).injective
    exact hs'.symm.trans ((congrArg (kleinSegment y (diagonal L • y)) h).trans ht')
  · exact Or.inr (Or.inl ⟨hend0 s s' hs' h.1, hend1 t t' ht' h.2⟩)
  · exact Or.inr (Or.inr ⟨hend1 s s' hs' h.1, hend0 t t' ht' h.2⟩)

end WP.V5.Local.ConformalWitness.OpenRootScreens
