import Papers.WP.Proof.Local.DisjointCarriers.MarkedCutPlaneTransport

/-! A simultaneous ordered cut retains both signed sides under the same
global isometry. In particular the two labels of a loop are preserved
even though they have the same downstairs vertex. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1250000

open Set Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicGaussBonnet

variable (Γ Δ : Subgroup SL(2, ℝ))
  [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (E : Γ ≃* Δ) (f : ℍ ≃ᵢ ℍ) (hE : ∀ (a : Γ) (z : ℍ), E a • f z = f (a • z))
  (Q : OrbitSurface Γ ≃ₜ OrbitSurface Δ)
  (hQ : ∀ z : ℍ, Q (OrbitSurface.projection Γ z) = OrbitSurface.projection Δ (f z))
  {r : ℕ} (κ : Fin r → Classes.Primitive Γ) (ξ : Fin r → Classes.Primitive Δ)
  (hκi : Function.Injective κ)
  (hκs : ∀ i, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ (κ i)).axis)
    (Ico 0 (Classes.length Γ (κ i))))
  (hκd : ∀ i j, i ≠ j → Disjoint (Classes.trace Γ (κ i)) (Classes.trace Γ (κ j)))
  (hξi : Function.Injective ξ)
  (hξs : ∀ i, InjOn (OrbitSurface.projection Δ ∘ (Classes.representative Δ (ξ i)).axis)
    (Ico 0 (Classes.length Δ (ξ i))))
  (hξd : ∀ i j, i ≠ j → Disjoint (Classes.trace Δ (ξ i)) (Classes.trace Δ (ξ j)))
  (hTrace : ∀ i, Classes.trace Δ (ξ i) = Q '' Classes.trace Γ (κ i))

local notation "F" => orderedCut Γ κ
local notation "J" => orderedCut Δ ξ
variable (hOpen : f '' cutOpen Γ (orderedCut Γ κ) = cutOpen Δ (orderedCut Δ ξ))
local notation "V" => orderedCutComponentEquiv Γ Δ f Q hQ F J hOpen

include hE hTrace hOpen in
/-- The side permutation of each genuinely ordered edge is induced by a
single transported wall and its two actual lifted chambers. -/
theorem orderedCutComponentEquiv_sideVertex :
    ∃ flip : Fin r → Bool, ∀ i j,
      V (sideVertex Γ κ hκi hκs hκd (i,j)) =
        sideVertex Δ ξ hξi hξs hξd (i,if flip i then j.rev else j) := by
  classical
  have hPair (i : Fin r) : ∃ b : Fin 2 → Fin 2, Function.Injective b ∧
      ∀ j, V (sideVertex Γ κ hκi hκs hκd (i,j)) = sideVertex Δ ξ hξi hξs hξd (i,b j) := by
    let hs := orderedCut_simple Γ κ hκs
    let hd := orderedCut_disjoint Γ κ hκd
    let hc := (orderedCutEquiv Γ κ hκi i).property
    have hex (j : Fin 2) := exists_adjacent_signed_chamber Γ F hs hd (κ i) hc (finTwoEquiv j)
    choose z hz hsign hfrontier using hex
    obtain ⟨e, he⟩ := image_ordered_axisLift Γ Δ E f hE Q hQ κ ξ hTrace i 1
    have hz' (j : Fin 2) : f (z j) ∈ cutOpen Δ J := hOpen.subset ⟨z j, hz j, rfl⟩
    have hfrontier' (j : Fin 2) :
        axisLift Δ (ξ i) e ⊆ frontier (pieceDomain Δ J (f (z j))) := by
      have hFr := (f.toHomeomorph.image_frontier (pieceDomain Γ F (z j))).trans
        (congrArg frontier (image_cutDomain Γ Δ f F J hOpen (z j) (hz j)))
      exact he ▸ hFr ▸ image_mono (hfrontier j)
    let b (j : Fin 2) := finTwoEquiv.symm (cutLiftSide Δ (f (z j)) (ξ i) e)
    refine ⟨b, ?_, ?_⟩
    · intro j k hjk
      apply finTwoEquiv.injective
      have hTarget := cutComponent_eq_of_common_signed_lift Δ J
        (orderedCut_simple Δ ξ hξs) (orderedCut_disjoint Δ ξ hξd)
        (f (z j)) (f (z k)) (hz' j) (hz' k) (ξ i)
        (orderedCutEquiv Δ ξ hξi i).property e (hfrontier' j) (hfrontier' k)
        (finTwoEquiv.symm.injective hjk)
      have hSource := Set.image_injective.mpr f.injective
        ((image_cutComponent Γ Δ f F J hOpen (z j) (hz j)).trans
          (hTarget.trans (image_cutComponent Γ Δ f F J hOpen (z k) (hz k)).symm))
      have hMem : z k ∈ cutComponent Γ F (z j) :=
        hSource.symm ▸ mem_cutComponent Γ F (z k) (hz k)
      have hStrict := component_oriented_strict Γ F (z j) (hz j) (κ i) hc 1 (z k) hMem
      have hSame : cutLiftSide Γ (z j) (κ i) 1 = cutLiftSide Γ (z k) (κ i) 1 := by
        apply decide_eq_decide.mpr
        by_cases hn : boundaryAxisAffine (liftFrame Γ (κ i) 1) (klein (z j)) < 0
        · exact iff_of_true hn (by simpa only [centerOrientedAffine, hn, ite_true] using hStrict)
        · have hp : 0 < boundaryAxisAffine (liftFrame Γ (κ i) 1) (klein (z k)) := by
            simpa only [centerOrientedAffine, hn, ite_false, ContinuousAffineMap.neg_apply, neg_lt_zero]
              using hStrict
          exact iff_of_false hn hp.not_gt
      exact (hsign j).symm.trans (hSame.trans (hsign k))
    · intro j
      have h₁ := original_sideVertex_of_lift Γ κ hκi hκs hκd i 1 (z j) (hz j) (hfrontier j)
      rw [hsign j, Equiv.symm_apply_apply] at h₁
      rw [h₁, orderedCutComponentEquiv_factoryVertex]
      exact (original_sideVertex_of_lift Δ ξ hξi hξs hξd i e (f (z j))
        (hz' j) (hfrontier' j)).symm
  choose b hb hSide using hPair
  refine ⟨fun i => decide (b i 0 = 1), ?_⟩
  intro i j
  have hne : b i 0 ≠ b i 1 := fun h => by
    have := hb i h
    omega
  have h01 : (b i 0 = 0 ∧ b i 1 = 1) ∨ (b i 0 = 1 ∧ b i 1 = 0) := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases h01 with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> rcases hj with rfl | rfl
  · simpa [h₀] using hSide i 0
  · simpa [h₀,h₁] using hSide i 1
  · simpa [h₀,show (0 : Fin 2).rev = 1 by decide] using hSide i 0
  · simpa [h₀,h₁,show (1 : Fin 2).rev = 0 by decide] using hSide i 1

end WP.V5.Stage1.DisjointCarriers
