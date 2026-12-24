import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeCuspsBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeSideTransportBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeGenusBetween
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween

/-! The exact native cut descriptor is invariant under arbitrary actual
original geometric markings across different complete marked surfaces. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 920000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.External

variable (Γ Λ : SurfaceGroup) {m n : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]
  (hAreaL : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (hAreaK : WP.Geometry.HyperbolicModel.OrbitSurface.area k.group univ ≠ ⊤)
  (β₀ : Fin n ≃ ParabolicCuspClass l.group) (β₁ : Fin n ≃ ParabolicCuspClass k.group)
  (f : Deck Γ ≃* Deck Λ) (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))
local notation "κ" => prescribedNativeTuple Γ l a
local notation "λ₀" => prescribedNativeTuple Λ k b
local notation "U" => orderedCut l.group κ
local notation "V" => orderedCut k.group λ₀
local notation "hU" => prescribedNativeTuple_simple_disjoint Γ l a ha
local notation "hV" => prescribedNativeTuple_simple_disjoint Λ k b hb
local notation "T" => originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k
local notation "D₀" => cutData l.group κ (hU).1 (hU).2.1 (hU).2.2 hAreaL β₀
local notation "D₁" => cutData k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 hAreaK β₁
local notation "J₀" => componentEquiv l.group κ (hU).1 (hU).2.1 (hU).2.2 hAreaL β₀
local notation "J₁" => componentEquiv k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 hAreaK β₁

private def flipTransportedNativeHalfSides (ε : Fin m → Bool) : Fin m × Fin 2 ≃ Fin m × Fin 2 where
  toFun e := (e.1,if ε e.1 then e.2.rev else e.2)
  invFun e := (e.1,if ε e.1 then e.2.rev else e.2)
  left_inv := fun e => by rcases e with ⟨i,j⟩; cases he : ε i <;> simp [he]
  right_inv := fun e => by rcases e with ⟨i,j⟩; cases he : ε i <;> simp [he]

/-- The original native cut descriptors have an actual isomorphism once
original cusp/shore incidence has been accounted for. -/
def originalNativeCutIsomorphism_of_marked_vertices
    (ε : Fin m → Bool) (G : ℍ ≃ₜ ℍ)
    (hG : ∀ (g : Deck Γ) (z : ℍ), G ((g : PSL2) • z) = (f g : PSL2) • G z)
    (hCusp : ∀ j, (T) (cuspVertex l.group U (β₀ j)) = cuspVertex k.group V (β₁ j))
    (hSide : ∀ i j, (T) (sideVertex l.group κ (hU).1 (hU).2.1 (hU).2.2 (i,j)) =
      sideVertex k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 (i,if ε i then j.rev else j)) :
    (D₀).Isomorphism D₁ := by
  let A := (J₀).symm.trans ((T).trans (J₁))
  have hCount (v : Components l.group U) :
      (bordered l.group U hAreaL (orderedCut_simple l.group κ (hU).2.1) (orderedCut_disjoint l.group κ (hU).2.2) v).cusps +
        (bordered l.group U hAreaL (orderedCut_simple l.group κ (hU).2.1) (orderedCut_disjoint l.group κ (hU).2.2) v).boundaries =
      (bordered k.group V hAreaK (orderedCut_simple k.group λ₀ (hV).2.1) (orderedCut_disjoint k.group λ₀ (hV).2.2) ((T) v)).cusps +
        (bordered k.group V hAreaK (orderedCut_simple k.group λ₀ (hV).2.1) (orderedCut_disjoint k.group λ₀ (hV).2.2) ((T) v)).boundaries := by
    let S := flipTransportedNativeHalfSides ε
    have hSideMap (e : Fin m × Fin 2) : (T) (sideVertex l.group κ (hU).1 (hU).2.1 (hU).2.2 e) =
        sideVertex k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 (S e) := hSide e.1 e.2
    let CB : {j : Fin n // cuspVertex l.group U (β₀ j) = v} ≃
        {j : Fin n // cuspVertex k.group V (β₁ j) = (T) v} := Equiv.subtypeEquivRight (fun j => by
      exact ⟨fun h => (hCusp j).symm.trans (congrArg (T) h),
        fun h => (T).injective ((hCusp j).trans h)⟩)
    let EB : {e : Fin m × Fin 2 // sideVertex l.group κ (hU).1 (hU).2.1 (hU).2.2 e = v} ≃
        {e : Fin m × Fin 2 // sideVertex k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 e = (T) v} :=
      Equiv.subtypeEquiv S (fun e => by rw [← hSideMap]; exact (T).injective.eq_iff.symm)
    have hc := Nat.card_congr ((markedIntrinsicCuspEquiv l.group U
      (orderedCut_simple l.group κ (hU).2.1) (orderedCut_disjoint l.group κ (hU).2.2) hAreaL β₀ v).trans
        (CB.trans ((markedIntrinsicCuspEquiv k.group V
          (orderedCut_simple k.group λ₀ (hV).2.1) (orderedCut_disjoint k.group λ₀ (hV).2.2) hAreaK β₁ ((T) v)).symm)))
    have he := Nat.card_congr ((sideFiberEquiv l.group κ (hU).1 (hU).2.1 (hU).2.2 v).trans
      (EB.trans ((sideFiberEquiv k.group λ₀ (hV).1 (hV).2.1 (hV).2.2 ((T) v)).symm)))
    simp only [Nat.card_fin] at hc
    exact congrArg₂ (· + ·) hc he
  refine ⟨A,ε,?_,?_,?_⟩
  · intro c
    have h := originalTransportedNativeVertexEquiv_genus_of_boundary_count Γ Λ a b ha hb f E hE l k hAreaL hAreaK
      G hG ((J₀).symm c) (hCount ((J₀).symm c))
    change (bordered k.group V hAreaK (orderedCut_simple k.group λ₀ (hV).2.1) (orderedCut_disjoint k.group λ₀ (hV).2.2)
      ((J₁).symm ((J₁) ((T) ((J₀).symm c))))).genus = _
    rw [(J₁).symm_apply_apply]
    exact h.symm
  · intro i
    change (J₁) ((T) ((J₀).symm ((J₀) (cuspVertex l.group U (β₀ i))))) = _
    rw [(J₀).symm_apply_apply,hCusp]
    rfl
  · intro i j
    change (J₁) ((T) ((J₀).symm ((J₀) (sideVertex l.group κ (hU).1 (hU).2.1 (hU).2.2 (i,j))))) = _
    rw [(J₀).symm_apply_apply,hSide]
    rfl

private theorem exists_original_transported_chamber_equiv_for_all_cuts
    (f₀ : Deck Γ ≃* Deck Λ) (hf₀ : ∀ i, (b i).deck = f₀ (a i).deck)
    (hArea : area Γ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f₀ g : PSL2) • F z) :
    ∃ C : Vertex Γ a ≃ Vertex Λ b,
      (∀ (g : Deck Γ) (c : Vertex Γ a), C (componentAction Γ a g c) = componentAction Λ b (f₀ g) (C c)) ∧
      (∀ (c : Vertex Γ a) (L : LiftedWall Γ a),
        L.val ⊆ frontier (componentRegion Γ a c) ↔
          (originalTransportedWallEquiv Γ Λ a b ha hb f₀ hf₀ L).val ⊆ frontier (componentRegion Λ b (C c))) := by
  by_cases h : Nonempty (Fin m)
  · exact exists_original_transported_chamber_equiv Γ Λ a b ha hb h.some f₀ hf₀ hArea F hF hAct
  have hFin (i : Fin m) : False := h ⟨i⟩
  have hNoCutOpen (Ω : SurfaceGroup) (c : Fin m → PSLAxis Ω) : CutTree.cutOpen Ω c = univ := by
    apply Set.eq_univ_of_forall
    intro z
    change projection Ω z ∉ ⋃ i, pslAxisTrace Ω (c i)
    intro hz
    obtain ⟨i,_⟩ := mem_iUnion.mp hz
    exact hFin i
  have hSub (Ω : SurfaceGroup) (c : Fin m → PSLAxis Ω) (x y : Vertex Ω c) : x = y := by
    apply eq_chambers_of_positiveChamber Ω c
    intro L
    obtain ⟨i,_,_⟩ := L.property
    exact (hFin i).elim
  let c₀ : Vertex Λ b := .mk ⟨UpperHalfPlane.I, (hNoCutOpen Λ b).symm ▸ mem_univ _⟩
  let a₀ : Vertex Γ a := .mk ⟨UpperHalfPlane.I, (hNoCutOpen Γ a).symm ▸ mem_univ _⟩
  let C : Vertex Γ a ≃ Vertex Λ b :=
    Equiv.ofBijective (fun _ => c₀) ⟨fun _ _ _ => hSub Γ a _ _,fun y => ⟨a₀,hSub Λ b _ y⟩⟩
  refine ⟨C,fun _ _ => hSub Λ b _ _,fun c L => ?_⟩
  obtain ⟨i,_,_⟩ := L.property
  exact (hFin i).elim

/-- The comparison of the two original geometric cuts retains their
equivariant upstairs chambers, their actual lifted wall incidences and
their exact descent to the labelled downstairs descriptor. -/
theorem exists_original_native_cut_marking_comparison
    (f₀ : Deck Γ ≃* Deck Λ) (hf₀ : ∀ i, (b i).deck = f₀ (a i).deck)
    (hArea : area Γ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f₀ g : PSL2) • F z)
    (hCusp : ∀ j : Fin n, ∃ (p : primitiveParabolics l.group) (q : primitiveParabolics k.group)
      (d : Deck Λ), β₀ j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
        β₁ j = Quotient.mk (parabolicCuspSetoid k.group) q ∧
        IsParabolicPSL (l.equivalence p.val : PSL2) ∧
        f₀ (l.equivalence p.val) = d*k.equivalence q.val*d⁻¹) :
    ∃ (C : Vertex Γ a ≃ Vertex Λ b)
      (hC : ∀ (g : Deck Γ) (c : Vertex Γ a), C (componentAction Γ a g c) = componentAction Λ b (f₀ g) (C c))
      (I : (D₀).Isomorphism D₁),
      (∀ (c : Vertex Γ a) (L : LiftedWall Γ a),
        L.val ⊆ frontier (componentRegion Γ a c) ↔
          (originalTransportedWallEquiv Γ Λ a b ha hb f₀ hf₀ L).val ⊆ frontier (componentRegion Λ b (C c))) ∧
      ∀ v : Components l.group U,
        (J₁).symm (I.vertexEquiv ((J₀) v)) =
          originalTransportedNativeVertexEquiv Γ Λ a b ha hb f₀ C hC l k v := by
  obtain ⟨C,hC,hInc⟩ := exists_original_transported_chamber_equiv_for_all_cuts Γ Λ a b ha hb f₀ hf₀ hArea F hF hAct
  obtain ⟨ε,hSide⟩ := originalTransportedNativeVertexEquiv_sideVertex Γ Λ a b ha hb f₀ hf₀ C hC l k hInc
  have hP (j : Fin n) : originalTransportedNativeVertexEquiv Γ Λ a b ha hb f₀ C hC l k
      (cuspVertex l.group U (β₀ j)) = cuspVertex k.group V (β₁ j) := by
    obtain ⟨p,q,d,hp,hq,hPar,hWord⟩ := hCusp j
    rw [hp,hq]
    exact originalTransportedNativeVertexEquiv_cuspVertex Γ Λ a b ha hb f₀ C hC l k p q hPar d hWord
  let I := originalNativeCutIsomorphism_of_marked_vertices Γ Λ a b ha hb l k hAreaL hAreaK β₀ β₁ f₀ C hC
    ε F hAct hP hSide
  refine ⟨C,hC,I,hInc,fun v => ?_⟩
  change (J₁).symm ((J₁) (originalTransportedNativeVertexEquiv Γ Λ a b ha hb f₀ C hC l k ((J₀).symm ((J₀) v)))) = _
  rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]

/-- Every original actual geometric marking with the prescribed primitive
curve and peripheral words preserves the entire native cut descriptor. -/
theorem nonempty_original_native_cut_isomorphism_of_marking
    (f₀ : Deck Γ ≃* Deck Λ) (hf₀ : ∀ i, (b i).deck = f₀ (a i).deck)
    (hArea : area Γ univ ≠ ⊤) (F : ℍ ≃ₜ ℍ) (hF : IsotopicToIdentity F)
    (hAct : ∀ (g : Deck Γ) (z : ℍ), F ((g : PSL2) • z) = (f₀ g : PSL2) • F z)
    (hCusp : ∀ j : Fin n, ∃ (p : primitiveParabolics l.group) (q : primitiveParabolics k.group)
      (d : Deck Λ), β₀ j = Quotient.mk (parabolicCuspSetoid l.group) p ∧
        β₁ j = Quotient.mk (parabolicCuspSetoid k.group) q ∧
        IsParabolicPSL (l.equivalence p.val : PSL2) ∧
        f₀ (l.equivalence p.val) = d*k.equivalence q.val*d⁻¹) :
    Nonempty ((D₀).Isomorphism D₁) := by
  obtain ⟨_,_,I,_,_⟩ := exists_original_native_cut_marking_comparison Γ Λ a b ha hb l k
    hAreaL hAreaK β₀ β₁ f₀ hf₀ hArea F hF hAct hCusp
  exact ⟨I⟩

end WP.V5.Local.CutTree
