import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ActualAmbientFullLift
import Mathlib.Topology.Algebra.MulAction

/-! A compact complementary disk cannot be nontrivially stabilized by a
free deck transformation. Its projected interior and its attached
frontier therefore have exactly the required separate injectivity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Pointwise

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FreeLoops

private theorem no_nontrivial_deck_compact_invariant (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (g : Γ) (K : Set ℍ)
    (hK : IsCompact K) (hNE : K.Nonempty)
    (hInv : ∀ n : ℤ, ∀ z ∈ K, (g ^ n) • z ∈ K) : g = 1 := by
  by_contra hn
  obtain ⟨z,hz⟩ := hNE
  obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall z
  have hFin := finite_bounded_deck_displacement Γ z R
  let : Finite {g : Γ // dist z ((g : SL(2, ℝ)) • z) ≤ R} := hFin.to_subtype
  let ι (n : ℤ) : {g : Γ // dist z ((g : SL(2, ℝ)) • z) ≤ R} :=
    ⟨g^n,by
      have h := hR (hInv n z hz)
      change dist z ((g^n) • z) ≤ R
      rw [dist_comm]
      exact h⟩
  have hInj : Injective ι := by
    intro m n h
    exact (injective_zpow_iff_not_isOfFinOrder.mpr
      (WP.V5.Stage1.FGCore.actual_deck_has_infinite_order Γ g hn)) (congrArg Subtype.val h)
  let : Finite ℤ := Finite.of_injective ι hInj
  exact not_finite ℤ

/-- The original deck projection is injective on a compact lifted
complementary closure, provided it is injective on the literal attachment
inside the original invariant lifted subsurface. -/
theorem projection_injOn_compact_exterior_closure (Γ : Subgroup SL(2, ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (W : Set ℍ) (hInv : Invariant Γ W)
    (z : ℍ) (hz : z ∈ Wᶜ)
    (V : Set ℍ) (hV : V = connectedComponentIn Wᶜ z)
    (hK : IsCompact (closure V)) (hAttach : closure V \ V ⊆ W)
    (hFrontInj : InjOn (OrbitSurface.projection Γ) (closure V \ V)) :
    InjOn (OrbitSurface.projection Γ) (closure V) := by
  have hVSub : V ⊆ Wᶜ := hV.symm ▸ connectedComponentIn_subset Wᶜ z
  have hzV : z ∈ V := hV.symm ▸ mem_connectedComponentIn hz
  have hFree (g : Γ) : g • W = W := by
    apply le_antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hInv g x hx
    · intro x hx
      refine ⟨g⁻¹ • x,hInv g⁻¹ x hx,?_⟩
      exact smul_inv_smul g x
  have hTrans (g : Γ) : g • V = connectedComponentIn Wᶜ (g • z) := by
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul g
    have hImage : e '' Wᶜ = Wᶜ := by
      rw [e.image_compl,show e '' W = W from hFree g]
    change e '' V = connectedComponentIn Wᶜ (e z)
    rw [hV,e.image_connectedComponentIn hz,hImage]
  have hPointW (a b : ℍ) (h : OrbitSurface.projection Γ a = OrbitSurface.projection Γ b)
      (hb : b ∈ W) : a ∈ W := by
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ b a).mp h.symm
    exact hg ▸ hInv g b hb
  intro a ha b hb he
  by_cases haV : a ∈ V
  · have hbV : b ∈ V := by
      by_contra hn
      exact (hVSub haV) (hPointW a b he (hAttach ⟨hb,hn⟩))
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff Γ a b).mp he
    have hb' : b ∈ connectedComponentIn Wᶜ (g • z) := hTrans g ▸ ⟨a,haV,hg⟩
    have hGV : g • V = V := by
      exact (hTrans g).trans ((connectedComponentIn_eq hb').trans
        ((connectedComponentIn_eq (hV ▸ hbV)).symm.trans hV.symm))
    let M := MulAction.stabilizer Γ V
    have hgM : g ∈ M := hGV
    have hCl (n : ℤ) : ∀ y ∈ closure V, (g^n) • y ∈ closure V := by
      let e : ℍ ≃ₜ ℍ := Homeomorph.smul (g^n)
      have hVn : e '' V = V := M.zpow_mem hgM n
      have hc : e '' closure V = closure V := by rw [e.image_closure,hVn]
      intro y hy
      exact hc ▸ mem_image_of_mem e hy
    have hg1 := no_nontrivial_deck_compact_invariant Γ g (closure V) hK
      ⟨z,subset_closure hzV⟩ hCl
    rw [hg1,one_smul] at hg
    exact hg
  · have hbV : b ∉ V := fun h => (hVSub h) (hPointW b a he.symm (hAttach ⟨ha,haV⟩))
    exact hFrontInj ⟨ha,haV⟩ ⟨hb,hbV⟩ he

end WP.V5.Stage1.SupportRelativeCandidate
