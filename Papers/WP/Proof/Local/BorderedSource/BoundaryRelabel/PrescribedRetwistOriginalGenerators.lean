import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualInversePrescribedSewing
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedContinuousRetwistAlgebra

/-! The initial placements selected by continuous marked retwisting can
be moved by original deck elements without changing the actual subgroup. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.GenuineChildCut WP.RandomGeometry.PlanarCut GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
  (C : Fin D.components → Vertex Γ cut) (step wallDeck : Fin r → Deck Γ)

local notation "a[" e "]" => D.edgeVertex (e,0)
local notation "b[" e "]" => D.edgeVertex (e,1)
local notation "U[" c "]" => componentRegion Γ cut c
local notation "W[" g ";" e "]" => originalLiftedWall Γ cut e g

/-- Original based chambers and signed sewing letters generate the same
original deck group under every simultaneous deck placement. -/
theorem original_prescribed_generated_of_deck_placements
    (hs : IsSimpleCut Γ cut) (root : Fin D.components)
    (hLabel : Injective (downstairsComponent Γ cut ∘ C))
    (hGroup : ∀ c, Deck (componentSurface Γ cut (C c)) = (ρ c).val.hom.range)
    (hWall : ∀ e, let a := componentAction Γ cut (step e) (C a[e])
      let b := C b[e]
      a ≠ b ∧ (W[wallDeck e;e]).val ⊆ frontier U[a] ∧ (W[wallDeck e;e]).val ⊆ frontier U[b])
    (u : Fin r → ℝ) (hMotion : ∀ e, (F.physicalRetwist u).motion e = (step e : PSL2))
    (q : Fin D.components → Deck Γ) :
    Deck Γ = GraphSeam.generated ((F.physicalRetwist u).nativeAlgebra fun c => (q c : PSL2)) := by
  let J := (F.physicalRetwist u).nativeAlgebra fun c => (q c : PSL2)
  let H := GraphSeam.generated J
  let C' (c : Fin D.components) := componentAction Γ cut (q c) (C c)
  let step' (e : Fin r) := q b[e] * step e * (q a[e])⁻¹
  let wall' (e : Fin r) := q b[e] * wallDeck e
  have hStep (e : Fin r) : (F.physicalRetwist u).forward (fun c => (q c : PSL2)) e = (step' e : PSL2) := by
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
      · change ((F.physicalRetwist u).forward (fun c => (q c : PSL2)) e)⁻¹ ∈ Deck Γ
        rw [hStep]
        exact (Deck Γ).inv_mem (step' e).property
      · change ((F.physicalRetwist u).forward (fun c => (q c : PSL2)) e) ∈ Deck Γ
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

/-- The actual initial subgroup and its named axes occur literally at one
parameter of the continuous retwist, even when spanning-tree normalization
changes the chosen lifts of the original chambers. -/
theorem exists_original_inverse_prescribed_retwist_family_on_tree
    (hs : IsSimpleCut Γ cut) (root : Fin D.components)
    (T : SimpleGraph (Fin D.components)) (hT : T.IsTree) (label : T.edgeSet → Fin r)
    (hTLabel : ∀ e, edgePair D (label e) = e.val)
    (hLabel : Injective (downstairsComponent Γ cut ∘ C))
    (hCh : ∀ c, U[C c] = interior (CoreCover.coreDomain (ρ c).val.hom.range))
    (hGroup : ∀ c, Deck (componentSurface Γ cut (C c)) = (ρ c).val.hom.range)
    (hWall : ∀ e, let a := componentAction Γ cut (step e) (C a[e])
      let b := C b[e]
      a ≠ b ∧ (W[wallDeck e;e]).val ⊆ frontier U[a] ∧ (W[wallDeck e;e]).val ⊆ frontier U[b])
    (hLeft : ∀ e, (fun z : ℍ => (step e : PSL2) • z) '' range
      (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 0)) = (W[wallDeck e;e]).val)
    (hRight : ∀ e, range (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 1)) =
      (W[wallDeck e;e]).val) :
    ∃ (s : Fin r → ℝ) (q : Fin D.components → C(Fin r → ℝ,PSL2)),
      q root = 1 ∧
      (∀ e t, q b[label e] t * (F.physicalRetwist t).motion (label e) = q a[label e] t) ∧
      (∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1) ∧
      Deck Γ = generated ((F.physicalRetwist s).nativeAlgebra fun c => q c s) ∧
      (∀ c, q c s ∈ Deck Γ) ∧
      ∀ i, ∃ a : Deck Γ, (F.physicalRetwist s).placedAxis (fun c => q c s) (i,1) =
        (W[a;i]).val := by
  let b : Fin D.components → PSL2 := fun _ => 1
  have hC (c : Fin D.components) : U[C c] = placedInterior (ρ := ρ) b c := by
    rw [hCh,placedInterior]
    change _ = (fun z : ℍ => (1 : PSL2) • z) '' _
    simp only [one_smul,image_id']
    rfl
  have hG (c : Fin D.components) :
      Deck (componentSurface Γ cut (C c)) = (F.nativeAlgebra b).group c := by
    rw [hGroup]
    change _ = ((ρ c).val.hom.range).map (MulAut.conj (1 : PSL2)).toMonoidHom
    have hId : (MulAut.conj (1 : PSL2)).toMonoidHom = MonoidHom.id PSL2 := by
      ext a
      simp
    rw [hId,Subgroup.map_id]
  have hL (e : Fin r) :
      (fun z : ℍ => (step e : PSL2) • z) '' F.placedAxis b (e,0) = (W[wallDeck e;e]).val := by
    change (fun z : ℍ => (step e : PSL2) • z) '' ((fun z : ℍ => (1 : PSL2) • z) ''
      range (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 0))) = _
    simpa only [one_smul,image_id'] using hLeft e
  have hR (e : Fin r) : F.placedAxis b (e,1) = (W[wallDeck e;e]).val := by
    change (fun z : ℍ => (1 : PSL2) • z) ''
      range (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 1)) = _
    simpa only [one_smul,image_id'] using hRight e
  obtain ⟨s,hStep,_⟩ := F.actual_inverse_prescribed_sewing b Γ cut C step wallDeck hs root hLabel hC hG hWall hL hR
  have hM (e : Fin r) : (F.physicalRetwist s).motion e = (step e : PSL2) := by
    simpa only [forward,b,one_mul,inv_one,mul_one] using hStep e
  obtain ⟨q,hRoot,hTree,hPaths,hLocal⟩ := F.continuousRetwistAlgebra_on_original_labelled_tree T hT label hTLabel root
  let d (c : Fin D.components) : Deck Γ := ⟨q c s,hLocal (Deck Γ) s (fun e => hM e ▸ (step e).property) c⟩
  have hDeck := F.original_prescribed_generated_of_deck_placements Γ cut C step wallDeck
    hs root hLabel hGroup hWall s hM d
  refine ⟨s,q,hRoot,hTree,hPaths,hDeck,fun c => (d c).property,fun e => ⟨d b[e] * wallDeck e,?_⟩⟩
  rw [placedAxis]
  change (fun z : ℍ => q b[e] s • z) '' range
    (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 1)) = _
  rw [hRight]
  change (fun z : ℍ => q b[e] s • z) '' ((fun z : ℍ => (wallDeck e : PSL2) • z) '' range (cut e).axis) = _
  rw [image_image]
  exact image_congr fun z _ => (mul_smul (q b[e] s) (wallDeck e : PSL2) z).symm

#print axioms exists_original_inverse_prescribed_retwist_family_on_tree

/-- The actual initial subgroup and its named axes occur literally at one
parameter of the continuous retwist, even when spanning-tree normalization
changes the chosen lifts of the original chambers. -/
theorem exists_original_inverse_prescribed_retwist_family
    (hs : IsSimpleCut Γ cut) (hConn : D.ConnectedWithin Finset.univ) (root : Fin D.components)
    (hLabel : Injective (downstairsComponent Γ cut ∘ C))
    (hCh : ∀ c, U[C c] = interior (CoreCover.coreDomain (ρ c).val.hom.range))
    (hGroup : ∀ c, Deck (componentSurface Γ cut (C c)) = (ρ c).val.hom.range)
    (hWall : ∀ e, let a := componentAction Γ cut (step e) (C a[e])
      let b := C b[e]
      a ≠ b ∧ (W[wallDeck e;e]).val ⊆ frontier U[a] ∧ (W[wallDeck e;e]).val ⊆ frontier U[b])
    (hLeft : ∀ e, (fun z : ℍ => (step e : PSL2) • z) '' range
      (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 0)) = (W[wallDeck e;e]).val)
    (hRight : ∀ e, range (WP.Geometry.HyperbolicModel.Axial.conjugateAxis (F.frame e 1)) =
      (W[wallDeck e;e]).val) :
    ∃ (s : Fin r → ℝ) (q : Fin D.components → C(Fin r → ℝ,PSL2)),
      q root = 1 ∧
      (∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1) ∧
      Deck Γ = generated ((F.physicalRetwist s).nativeAlgebra fun c => q c s) ∧
      (∀ c, q c s ∈ Deck Γ) ∧
      ∀ i, ∃ a : Deck Γ, (F.physicalRetwist s).placedAxis (fun c => q c s) (i,1) =
        (W[a;i]).val := by
  obtain ⟨T,_,hT,label,_,hTLabel,_,_⟩ := labelled_spanning_tree_placement_of_group D hConn root (fun _ => (1 : PSL2))
  obtain ⟨s,q,hRoot,_,hPaths,hDeck,hQ,hA⟩ := F.exists_original_inverse_prescribed_retwist_family_on_tree
    Γ cut C step wallDeck hs root T hT label hTLabel hLabel hCh hGroup hWall hLeft hRight
  exact ⟨s,q,hRoot,hPaths,hDeck,hQ,hA⟩

#print axioms exists_original_inverse_prescribed_retwist_family

#print axioms original_prescribed_generated_of_deck_placements

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
