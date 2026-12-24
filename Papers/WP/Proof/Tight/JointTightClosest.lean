import Papers.WP.Proof.Tight.JointTightShortArc

/-! A shortest representative of any available embedded arc realizes
the distance between its two complete wall lifts. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightClosest
open Set Function Metric
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.CutTree
open WP.V5.Stage1 WP.V5.Stage1.CoherentLift WP.V5.Local.ParabolicCut WP.V5.Local.CoreSL
open TightShortArc

variable {Γ : SurfaceGroup} {m : ℕ} (A : Fin m → PSLAxis Γ) (ha : IsSimpleCut Γ A)
    (N : Subgroup (Deck Γ)) [N.Normal]
local notation "W" => LiftedWall Γ A

include ha in
theorem closest {b : ℝ} (h : Arc A N b) :
  ∃ E F : W, Apart A N E F ∧ ∃ f : ℝ → ℍ, ∃ r : ℝ,
    Isometry f ∧ 0 < r ∧ r ≤ b ∧ f 0 ∈ E.val ∧ f r ∈ F.val ∧
    (∀ t ∈ Ioo 0 r, f t ∈ CutTree.cutOpen Γ A) ∧
    InjOn (projection Γ ∘ f) (Ico 0 r) ∧
    (∀ x ∈ E.val, ∀ y ∈ F.val, r ≤ dist x y) ∧
    ∃ c : Vertex Γ A, CuspRun.Through c f 0 r ∧
      E.val ⊆ frontier (componentRegion Γ A c) ∧ F.val ⊆ frontier (componentRegion Γ A c) := by
  obtain ⟨X,Y,hXY,g,t,hg,hp,hl,hX,hY,_⟩ := h
  obtain ⟨U,V,hUV,u,hu,v,hv,_,hlt,hm⟩ := minimum A ha N X Y hXY _ _ hX hY
  obtain ⟨E,F,hEF,f,r,hf,hr,hle,hE,hF,hi,hj,hc⟩ := of_pair A ha N U V hUV u v hu hv
  have hb : dist (g 0) (g t) = t := by
    rw [hg.dist_eq, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hp]
  exact ⟨E,F,hEF,f,r,hf,hr,hle.trans (hlt.trans (hb.trans_le hl)),hE,hF,hi,hj,
    fun x hx y hy => hle.trans (hm E F hEF x hx y hy),hc⟩

end WP.V5.GenuineChildCut.TightClosest
end
