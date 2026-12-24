import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMaximalFineCutPants
import Papers.WP.Proof.Geometry.ActualSelectedPiecePantsExtension

/-! Every nonempty bounded partial cut below the actual geometric rank
can be enlarged by a new original simple cuff with uniform length control. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.Geometry.HyperbolicModel.FiniteCut

open PrimitiveAxisBridge ConvexDomain CompleteFiniteType MarkedCut GlobalFactory
open WP.Geometry.HyperbolicCusps WP.V5.Local.Statements WP.V5.GenuineChildCut
open WP.External.HyperbolicPacking

/-- The actual marked dimension identity finds a positive-dimensional
component of a partial cut, and its original physical contact adds a cuff. -/
theorem exists_actual_bounded_cuff_extend_partial_cut
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤)
    {n : ℕ} (β : Fin n ≃ ParabolicCuspClass Γ)
    (F : Finset (Classes.Primitive Γ)) (hF : F.Nonempty)
    (hs : ∀ c ∈ F, InjOn
      (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
      (Ico 0 (Classes.length Γ c)))
    (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
    (bound : ℝ) (hOld : ∀ c ∈ F, Classes.length Γ c ≤ bound)
    (hCount : F.card < pantsDimension (completeBorderedGeometry Γ hf).genus n) :
    ∃ b : Classes.Primitive Γ, b ∉ F ∧
      Classes.length Γ b ≤ 4*((OrbitSurface.area Γ univ).toReal + bound) ∧
      InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ b).axis)
        (Ico 0 (Classes.length Γ b)) ∧
      ∀ c ∈ F, Disjoint (Classes.trace Γ b) (Classes.trace Γ c) := by
  classical
  let A := completeBorderedGeometry Γ hf
  have ht : WP.Stable A.genus n := by
    have h := completeBorderedGeometry_stability Γ hf
    rw [ambient_cusps_eq Γ hf β] at h
    exact h
  let e : Fin F.card ≃ F := (F.equivFin).symm
  let κ : Fin F.card → Classes.Primitive Γ := fun i => (e i).val
  have hi : Injective κ := Subtype.val_injective.comp e.injective
  have hκs (i : Fin F.card) : InjOn
      (OrbitSurface.projection Γ ∘ (Classes.representative Γ (κ i)).axis)
      (Ico 0 (Classes.length Γ (κ i))) := hs _ (e i).property
  have hκd (i j : Fin F.card) (hij : i ≠ j) :
      Disjoint (Classes.trace Γ (κ i)) (Classes.trace Γ (κ j)) :=
    hd _ (e i).property _ (e j).property (fun h => hij (hi h))
  let F' := orderedCut Γ κ
  have hF' : F' = F := by
    ext c
    change c ∈ Finset.univ.image κ ↔ c ∈ F
    rw [Finset.mem_image]
    constructor
    · rintro ⟨i,_,rfl⟩
      exact (e i).property
    · intro hc
      obtain ⟨i,hi'⟩ := e.surjective ⟨c,hc⟩
      exact ⟨i,Finset.mem_univ _,congrArg Subtype.val hi'⟩
  let hS := orderedCut_simple Γ κ hκs
  let hD := orderedCut_disjoint Γ κ hκd
  let D := cutData Γ κ hi hκs hκd hf β
  have hDim := pantsDimension_cut_add D ht (native_marked_vertex_stable Γ κ hi hκs hκd hf β)
    (cut_euler Γ κ hi hκs hκd hf β)
  obtain ⟨c,hc⟩ : ∃ c : Fin D.components, 0 < pantsDimension (D.genus c) (D.boundaryCount c) := by
    by_contra! h
    have hh (i : Fin D.components) : pantsDimension (D.genus i) (D.boundaryCount i) = 0 :=
      Nat.eq_zero_of_not_pos (not_lt.mpr (h i))
    simp [hh] at hDim
    change F.card < pantsDimension A.genus n at hCount
    omega
  let v := (componentEquiv Γ κ hi hκs hκd hf β).symm c
  let z := GlobalFactory.lift Γ F' v
  let hz := lift_mem Γ F' v
  let G := pieceGroup Γ F' z
  let C := pieceDomain Γ F' z
  let Q := OriginalBD.borderedGeometry Γ F' z hz hf hS hD
  let := finite_cut_boundary_components Γ F' hS hD z hz
  let := finite_finiteCutCuspClasses Γ F' z hz hf
  have hB : D.boundaryCount c = Q.boundaries + Q.cusps :=
    Nat.card_eq_fintype_card.symm.trans ((Nat.card_congr
      (nativeMarkedBoundaryDescriptorEquiv Γ κ hi hκs hκd hf β c).symm).trans Nat.card_sum)
  have hNeed : 0 < pantsDimension Q.genus (Q.cusps + Q.boundaries) := by
    rw [hB,Nat.add_comm] at hc
    exact hc
  have hF'n : F'.Nonempty := hF'.symm ▸ hF
  have hBound (b : Classes.Primitive Γ) (hb : b ∈ F') : Classes.length Γ b ≤ bound :=
    hOld b (hF' ▸ hb)
  obtain ⟨b,hb,hbLen,hbSimple,_,hbAway⟩ :=
    exists_actual_selected_piece_pants_extension Γ F' hF'n hS hD z hz hf bound hBound hNeed
  rw [hF'] at hb hbAway
  exact ⟨b,hb,hbLen,hbSimple,hbAway⟩

end WP.Geometry.HyperbolicModel.FiniteCut
