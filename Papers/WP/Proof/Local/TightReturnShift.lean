import Papers.WP.Proof.Tight.JointCuspCorner
import Papers.WP.Proof.Local.TightReturnParameter
import Papers.WP.Proof.Local.TightReturnRead

/-! With the feet placed, the arc embeds on the closed interval. -/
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
open WP.V5.Local.FN WP.V5.Local.BasedCarrier WP.V5.Local.ParabolicCut

variable {Γ : SurfaceGroup} {m : ℕ} {A : Fin m → PSLAxis Γ} (c : Vertex Γ A)
  (l : SL2Lift (Deck Γ)) [IsCancelSMul l.group ℍ]
local notation "W" => LiftedWall Γ A

local notation "pr" => OrbitSurface.projection l.group
local notation "C" => componentRegion Γ A c

omit [IsCancelSMul l.group ℍ] in
theorem clear (E : W) {x z : ℍ} (hx : x ∈ CutTree.cutOpen Γ A) (hz : z ∈ E.val) :
    (pr) x ≠ (pr) z := by
  intro he
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group x z).mp he
  exact TightBridgeArc.away A E hx hz (l.equivalence g) ((lift_action _ l g x).trans hg)

omit [IsCancelSMul l.group ℍ] in
theorem closed (F : W) (a : ℝ → ℍ) (r : ℝ)
    (hy : a r ∈ F.val)
    (ho : ∀ t ∈ Ioo 0 r, a t ∈ CutTree.cutOpen Γ A)
    (hi : InjOn (projection Γ ∘ a) (Ico 0 r))
    (hn : (pr) (a 0) ≠ (pr) (a r)) : InjOn ((pr) ∘ a) (Icc 0 r) := by
  have h (s) (hs : s ∈ Ico 0 r) : (pr) (a s) ≠ (pr) (a r) := by
    rcases hs.1.eq_or_lt with h|h
    · exact h ▸ hn
    exact clear l F (ho s ⟨h,hs.2⟩) hy
  intro s hs t ht he
  rcases hs.2.eq_or_lt with h₁|h₁ <;> rcases ht.2.eq_or_lt with h₂|h₂
  · exact h₁.trans h₂.symm
  · exact (h t ⟨ht.1,h₂⟩ (h₁ ▸ he.symm)).elim
  · exact (h s ⟨hs.1,h₁⟩ (h₂ ▸ he)).elim
  obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff l.group (a s) (a t)).mp he
  exact hi ⟨hs.1,h₁⟩ ⟨ht.1,h₂⟩ ((projection_eq_iff Γ _ _).mpr
    ⟨l.equivalence g,(lift_action _ l g _).trans hg⟩)

omit [IsCancelSMul l.group ℍ] in
theorem period (u : ℝ → ℍ) (L : ℝ) (p : Deck Γ)
    (hs : ∀ t, (p : PSL2) • u t = u (t + L)) :
    Periodic ((pr) ∘ u) L := by
  intro t
  exact (OrbitSurface.projection_eq_iff l.group _ _).mpr
    ⟨(l.equivalence.symm p)⁻¹, inv_smul_eq_iff.mpr ((read l p _).trans (hs t)).symm⟩

omit [IsCancelSMul l.group ℍ] in
theorem return_bound (u a : ℝ → ℍ) (hu : Isometry u) (ha : Isometry a)
    (r b t : ℝ) (hr : 0 < r) (d q : Deck Γ)
    (hy : a r = (q : PSL2) • u b)
    (he : (d : PSL2) • a 0 = (q : PSL2) • u t) :
    physicalLength (d : PSL2) ≤ r + |b - t| := by
  apply le_trans (CuspCorner.upper d (a 0))
  apply (dist_triangle _ (a r) _).trans
  rw [ha.dist_eq,Real.dist_eq,zero_sub,abs_neg,abs_of_pos hr,he,hy,
    (isometry_smul ℍ (q : PSL2)).dist_eq,hu.dist_eq,Real.dist_eq]

end WP.V5.GenuineChildCut.TightReturn
end
