import Papers.WP.Proof.Local.TightReturnFrame

/-! A shortest pair of feet is distinct on a single side of the cut. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.GenuineChildCut.TightReturn
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.Geometry.HyperbolicModel Axial Axial.Classification WP.Geometry.HyperbolicCollar
open WP.V5.Stage1.FirstExteriorArc WP.V5.Stage1.CoherentLift

variable {Γ : SurfaceGroup} {m : ℕ} {A : Fin m → PSLAxis Γ} (c : Vertex Γ A)
local notation "C" => componentRegion Γ A c

variable (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
open ConvexDomain

include l in
theorem distinct (E F : LiftedWall Γ A) (hne : E ≠ F)
    (a : ℝ → ℍ) (ha : Isometry a) (r : ℝ) (ht : CuspRun.Through c a 0 r)
    (hx : a 0 ∈ E.val) (hy : a r ∈ F.val)
    (hm : ∀ x ∈ E.val, ∀ y ∈ F.val, r ≤ dist x y)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) = E.val)
    (d : Deck Γ) (hd : d • c = c) (he : moveWall Γ A d E = F) :
    (d : PSL2) • a 0 ≠ a r := by
  intro h
  let δ := l.equivalence.symm d
  have hδ : δ • a 0 = a r := (read l d _).trans h
  let S : Set (Set ℍ) := {E.val,F.val}
  have hM : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → ∀ x ∈ U, ∀ y ∈ V, r ≤ dist x y := by
    rintro U (rfl|rfl) V (rfl|rfl) hn x hx y hy
    · exact (hn rfl).elim
    · exact hm x hx y hy
    · rw [dist_comm]; exact hm y hy x hx
    exact (hn rfl).elim
  have hMove : (fun z : ℍ => δ • z) '' E.val ∈ S := by
    have heq : (fun z : ℍ => δ • z) = fun z => (d : PSL2) • z :=
      funext (read l d)
    rw [heq]
    exact Or.inr (congrArg Subtype.val he)
  obtain ⟨u,hu⟩ := (hP.symm.subset hx)
  have hLine := FiniteCut.closest_contact_endpoint_transport_preserves_line l.group
    S E.val F.val (Or.inl rfl) (Or.inr rfl) (fun hh => hne (Subtype.ext hh))
    a ha r ht.1 hx hy hM P u hu hP.subset δ hδ hMove
  obtain ⟨q,hq⟩ := shift_of_line_preserved l.group a ha δ hLine
  have hqr : q = r := by
    simpa only [zero_add] using ha.injective ((hq 0).symm.trans hδ)
  have hp := ht.2.2.2 (r/2) ⟨half_pos ht.1,half_lt_self ht.1⟩
  have hpos : (d : PSL2) • a (-(r/2)) = a (r/2) := by
    rw [← read l d, hq, hqr, show -(r/2)+r = r/2 by ring]
  have hn : d⁻¹ • c = c := inv_smul_eq_iff.mpr hd.symm
  have hneg := stays c hn hp
  change (d : PSL2)⁻¹ • a (r/2) ∈ C at hneg
  rw [← hpos, inv_smul_smul] at hneg
  exact ht.2.1 (CuspRun.between c a ha _ _ _ hneg hp (neg_nonpos.mpr (half_pos ht.1).le)
    (half_pos ht.1).le)

end WP.V5.GenuineChildCut.TightReturn
end
