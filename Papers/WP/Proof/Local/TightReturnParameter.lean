import Papers.WP.Proof.Local.TightReturnWall
import Papers.WP.Proof.Local.TightReturnFeet
import Papers.WP.Proof.Tight.JointTightBridgeArc

/-! Move the endpoint into a fundamental interval on the initial wall. -/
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
open WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut

variable {Γ : SurfaceGroup} {m : ℕ} {A : Fin m → PSLAxis Γ} (c : Vertex Γ A)
  (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
local notation "W" => LiftedWall Γ A

include l in
theorem place (E F : W) (hne : E ≠ F)
    (a : ℝ → ℍ) (ha : Isometry a) (r : ℝ) (ht : CuspRun.Through c a 0 r)
    (hx : a 0 ∈ E.val) (hy : a r ∈ F.val)
    (hm : ∀ x ∈ E.val, ∀ y ∈ F.val, r ≤ dist x y)
    (P : SL(2, ℝ)) (hP : range (conjugateAxis P) = E.val)
    (u : ℝ → ℍ) (hu : range u = E.val) (h₀ : a 0 = u 0)
    (L : ℝ) (hL : 0 < L) (p : Deck Γ) (hp : p • c = c)
    (hs : ∀ t, (p : PSL2) • u t = u (t + L))
    (d : Deck Γ) (hd : d • c = c) (he : moveWall Γ A d E = F) :
    ∃ (q : Deck Γ) (b : ℝ), 0 < b ∧ b < L ∧ q • c = c ∧ moveWall Γ A q E = F ∧
      a r = (q : PSL2) • u b := by
  have hy₀ := hy
  rw [← he] at hy
  obtain ⟨z,hz,hz'⟩ := hy
  obtain ⟨t,rfl⟩ := hu.symm.subset hz
  obtain ⟨b,j,hb,hj⟩ := axis_parameter_period_reduction L t hL
  let q := d * p ^ j
  have hq : q • c = c := by
    have hm : p ∈ MulAction.stabilizer (Deck Γ) c := hp
    have hn : p ^ j • c = c := (MulAction.stabilizer (Deck Γ) c).zpow_mem hm j
    rw [show q = d * p ^ j from rfl, mul_smul,hn,hd]
  have hshift (s : ℝ) : (q : PSL2) • u s = (d : PSL2) • u (s + j * L) := by
    change ((d : PSL2) * (p : PSL2) ^ j) • u s = _
    rw [mul_smul, psl_zpow_smul_axis _ _ _ hs]
  have hmove : moveWall Γ A q E = F := by
    rw [← he]
    apply Subtype.ext
    change (fun z => (q : PSL2) • z) '' E.val = (fun z => (d : PSL2) • z) '' E.val
    rw [← hu, ← range_comp, ← range_comp]
    apply Subset.antisymm
    · rintro _ ⟨s,rfl⟩
      exact ⟨_,(hshift s).symm⟩
    rintro _ ⟨s,rfl⟩
    refine ⟨s - j * L,?_⟩
    simp only [comp_apply,hshift,sub_add_cancel]
  have hlast : (q : PSL2) • u b = a r := by rw [hshift, ← hj]; exact hz'
  refine ⟨q,b,hb.1.lt_of_ne ?_,hb.2,hq,hmove,hlast.symm⟩
  intro h
  apply distinct c l E F hne a ha r ht hx hy₀
    hm P hP q hq hmove
  rw [h₀, h, hlast]

end WP.V5.GenuineChildCut.TightReturn
end
