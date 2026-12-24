import Papers.WP.Proof.Local.DisjointCarriers.ActualInverseReferenceSewing

/-! Changing the chosen lifts of the actual original chambers by deck
elements leaves the generated original group fixed. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.GenuineChildCut WP.RandomGeometry.PlanarCut GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ}

variable (F : ReferencePantsGraphFrames D x P ρ τ) (Γ : SurfaceGroup)
  (cut : Fin r → PSLAxis Γ) (C : Fin D.components → Vertex Γ cut)
  (step wallDeck : Fin r → Deck Γ)

local notation "a[" e "]" => D.edgeVertex (e,0)
local notation "b[" e "]" => D.edgeVertex (e,1)
local notation "U[" c "]" => componentRegion Γ cut c
local notation "W[" g ";" e "]" => originalLiftedWall Γ cut e g

/-- Original based chambers and signed sewing letters generate the same
original deck group under every simultaneous deck placement. -/
theorem original_reference_generated_of_deck_placements
    (hs : IsSimpleCut Γ cut) (root : Fin D.components)
    (hLabel : Injective (downstairsComponent Γ cut ∘ C))
    (hGroup : ∀ c, Deck (componentSurface Γ cut (C c)) = (ρ c).val.hom.range)
    (hWall : ∀ e, let a := componentAction Γ cut (step e) (C a[e])
      let b := C b[e]
      a ≠ b ∧ (W[wallDeck e;e]).val ⊆ frontier U[a] ∧ (W[wallDeck e;e]).val ⊆ frontier U[b])
    (hMotion : ∀ e, F.motion e = (step e : PSL2))
    (q : Fin D.components → Deck Γ) :
    Deck Γ = GraphSeam.generated (F.nativeAlgebra fun c => (q c : PSL2)) := by
  let J := F.nativeAlgebra fun c => (q c : PSL2)
  let H := GraphSeam.generated J
  let C' (c : Fin D.components) := componentAction Γ cut (q c) (C c)
  let step' (e : Fin r) := q b[e] * step e * (q a[e])⁻¹
  let wall' (e : Fin r) := q b[e] * wallDeck e
  have hStep (e : Fin r) : F.forward (fun c => (q c : PSL2)) e = (step' e : PSL2) := by
    rw [forward,hMotion]
    rfl
  have hGroup' (c : Fin D.components) :
      (J.group c) = (Deck (componentSurface Γ cut (C c))).map (MulAut.conj (q c : PSL2)).toMonoidHom := by
    rw [hGroup]
    rfl
  have hSub : H ≤ Deck Γ := by
    unfold H GraphSeam.generated
    rw [Subgroup.closure_le]
    rintro g (⟨c,hc⟩ | ⟨⟨e,j⟩,rfl⟩)
    · rw [hGroup'] at hc
      obtain ⟨a,ha,rfl⟩ := Subgroup.mem_map.mp hc
      exact (Deck Γ).mul_mem ((Deck Γ).mul_mem (q c).property
        (subgroupPSL_le Γ (componentStabilizer Γ cut (C c)) ha)) ((Deck Γ).inv_mem (q c).property)
    · fin_cases j
      · change (F.forward (fun c => (q c : PSL2)) e)⁻¹ ∈ Deck Γ
        rw [hStep]
        exact (Deck Γ).inv_mem (step' e).property
      · change (F.forward (fun c => (q c : PSL2)) e) ∈ Deck Γ
        rw [hStep]
        exact (step' e).property
  have hLabel' : Injective (downstairsComponent Γ cut ∘ C') := by
    have h (c : Fin D.components) : downstairsComponent Γ cut (C' c) = downstairsComponent Γ cut (C c) :=
      ((CutTree.Classical.downstairs_component_orbit Γ cut hs (C c) (C' c)).mpr ⟨q c,rfl⟩).symm
    intro a b hab
    exact hLabel ((h a).symm.trans (hab.trans (h b)))
  have hWall' (e : Fin r) : let a := componentAction Γ cut (step' e) (C' a[e])
      let b := C' b[e]
      a ≠ b ∧ (W[wall' e;e]).val ⊆ frontier U[a] ∧ (W[wall' e;e]).val ⊆ frontier U[b] := by
    obtain ⟨hn,hA,hB⟩ := hWall e
    have hLeft : componentAction Γ cut (step' e) (C' a[e]) =
        componentAction Γ cut (q b[e]) (componentAction Γ cut (step e) (C a[e])) := by
      change (q b[e] * step e * (q a[e])⁻¹) • (q a[e] • C a[e]) = q b[e] • (step e • C a[e])
      rw [mul_smul,inv_smul_smul,mul_smul]
    have hL : moveWall Γ cut (q b[e]) W[wallDeck e;e] = W[wall' e;e] := by
      apply Subtype.ext
      change (fun p : ℍ => (q b[e] : PSL2) • p) ''
        ((fun p : ℍ => (wallDeck e : PSL2) • p) '' range (cut e).axis) = _
      rw [image_image]
      apply image_congr
      intro p _
      change (q b[e] : PSL2) • ((wallDeck e : PSL2) • p) =
        ((q b[e] : PSL2) * (wallDeck e : PSL2)) • p
      rw [mul_smul]
    dsimp only
    rw [hLeft,←hL]
    exact ⟨fun he => hn ((componentAction Γ cut (q b[e])).injective he),
      moveWall_frontier Γ cut _ _ hA,moveWall_frontier Γ cut _ _ hB⟩
  let N := H.comap (Deck Γ).subtype
  have hN : N = ⊤ := actual_cut_graph_deck_generated Γ cut hs root C' hLabel'
    (fun e => a[e]) (fun e => b[e]) step' wall' hWall' N
    (fun c g hg => by
      let d : Deck Γ := (q c)⁻¹ * g * q c
      have hD : d ∈ componentStabilizer Γ cut (C c) := by
        change (g : Deck Γ) • (q c • C c) = q c • C c at hg
        change ((q c)⁻¹ * g * q c) • C c = C c
        rw [mul_smul,mul_smul,hg,inv_smul_smul]
      have hd : (d : PSL2) ∈ Deck (componentSurface Γ cut (C c)) :=
        Subgroup.mem_map.mpr ⟨d,hD,rfl⟩
      have hg' : (g : PSL2) ∈ J.group c := by
        rw [hGroup']
        refine Subgroup.mem_map.mpr ⟨d,hd,?_⟩
        change (q c : PSL2) * ((q c : PSL2)⁻¹ * (g : PSL2) * (q c : PSL2)) * (q c : PSL2)⁻¹ = _
        group
      exact (vertexInGenerated (A := J) c ⟨g,hg'⟩).property)
    (fun e => by
      change (step' e : PSL2) ∈ H
      rw [←hStep]
      exact (seamInGenerated (A := J) (e,1)).property)
  refine le_antisymm ?_ hSub
  intro g hg
  exact (hN.symm ▸ (Subgroup.mem_top _ : (⟨g,hg⟩ : Deck Γ) ∈ ⊤) : (⟨g,hg⟩ : Deck Γ) ∈ N)

end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
