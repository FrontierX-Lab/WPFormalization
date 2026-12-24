import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedSideVertex
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalNativeMarkedVertexGenus

/-! Assemble the genuine native cut descriptor from the original marked
chamber action and its exact physical side and original cusp labels. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 760000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  {m n : ℕ} (cut : Fin m → PSLAxis Γ) (hs : IsSimpleCut Γ cut)
  (hf : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (β : Fin n ≃ ParabolicCuspClass l.group)
  (f : MulAut (Deck Γ)) (E : Vertex Γ cut ≃ Vertex Γ cut)
  (hE : ∀ g : Deck Γ, ∀ c : Vertex Γ cut,
    E (componentAction Γ cut g c) = componentAction Γ cut (f g) (E c))

local notation "κ" => prescribedNativeTuple Γ l cut
local notation "U" => orderedCut l.group κ
local notation "hTuple" => prescribedNativeTuple_simple_disjoint Γ l cut hs
local notation "hI" => (hTuple).1
local notation "hS" => (hTuple).2.1
local notation "hD" => (hTuple).2.2
local notation "V" => originalNativeMarkedVertexEquiv Γ l cut hs f E hE
local notation "D" => cutData l.group κ hI hS hD hf β
local notation "J" => componentEquiv l.group κ hI hS hD hf β

private def flipNativeHalfSides (ε : Fin m → Bool) : Fin m × Fin 2 ≃ Fin m × Fin 2 where
  toFun e := (e.1,if ε e.1 then e.2.rev else e.2)
  invFun e := (e.1,if ε e.1 then e.2.rev else e.2)
  left_inv := fun e => by rcases e with ⟨i,j⟩; cases he : ε i <;> simp [he]
  right_inv := fun e => by rcases e with ⟨i,j⟩; cases he : ε i <;> simp [he]

/-- The actual original cut graph has exactly the induced signed flip once
its marked original cusp and half-side incidences are accounted for. -/
theorem nativeCutDescriptorFlip_of_marked_vertices
    (ε : Fin m → Bool) (G : ℍ ≃ₜ ℍ)
    (hG : ∀ (g : Deck Γ) (z : ℍ), G ((g : PSL2) • z) = (f g : PSL2) • G z)
    (hCusp : ∀ j, (V) (cuspVertex l.group U (β j)) = cuspVertex l.group U (β j))
    (hSide : ∀ i j, (V) (sideVertex l.group κ hI hS hD (i,j)) =
      sideVertex l.group κ hI hS hD (i,if ε i then j.rev else j)) :
    (D).FlipPreserves ε := by
  let α := (J).symm.trans ((V).trans (J))
  have hCount (v : Components l.group U) :
      (bordered l.group U hf (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) v).cusps +
        (bordered l.group U hf (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) v).boundaries =
      (bordered l.group U hf (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) ((V) v)).cusps +
        (bordered l.group U hf (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) ((V) v)).boundaries := by
    let S := flipNativeHalfSides ε
    have hSideMap (e : Fin m × Fin 2) : (V) (sideVertex l.group κ hI hS hD e) =
        sideVertex l.group κ hI hS hD (S e) := hSide e.1 e.2
    let CB : {j : Fin n // cuspVertex l.group U (β j) = v} ≃
        {j : Fin n // cuspVertex l.group U (β j) = (V) v} := Equiv.subtypeEquivRight (fun j => by
      exact ⟨fun h => (hCusp j).symm.trans (congrArg (V) h),
        fun h => (V).injective ((hCusp j).trans h)⟩)
    let EB : {e : Fin m × Fin 2 // sideVertex l.group κ hI hS hD e = v} ≃
        {e : Fin m × Fin 2 // sideVertex l.group κ hI hS hD e = (V) v} :=
      Equiv.subtypeEquiv S (fun e => by rw [← hSideMap]; exact (V).injective.eq_iff.symm)
    have hc := Nat.card_congr ((markedIntrinsicCuspEquiv l.group U
      (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) hf β v).trans
        (CB.trans ((markedIntrinsicCuspEquiv l.group U
          (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD) hf β ((V) v)).symm)))
    have he := Nat.card_congr ((sideFiberEquiv l.group κ hI hS hD v).trans
      (EB.trans ((sideFiberEquiv l.group κ hI hS hD ((V) v)).symm)))
    simp only [Nat.card_fin] at hc
    exact congrArg₂ (· + ·) hc he
  refine ⟨α,?_,?_,?_⟩
  · intro c
    have h := originalNativeMarkedVertexEquiv_genus_of_boundary_count Γ l cut hs hf f E hE G hG
      ((J).symm c) (hCount ((J).symm c))
    change (bordered l.group U hf (orderedCut_simple l.group κ hS) (orderedCut_disjoint l.group κ hD)
      ((J).symm ((J) ((V) ((J).symm c))))).genus = _
    rw [(J).symm_apply_apply]
    exact h.symm
  · intro i
    change (J) ((V) ((J).symm ((J) (cuspVertex l.group U (β i))))) = _
    rw [(J).symm_apply_apply,hCusp]
    rfl
  · intro i j
    change (J) ((V) ((J).symm ((J) (sideVertex l.group κ hI hS hD (i,j))))) = _
    rw [(J).symm_apply_apply,hSide]
    rfl

end WP.V5.Local.CutTree
