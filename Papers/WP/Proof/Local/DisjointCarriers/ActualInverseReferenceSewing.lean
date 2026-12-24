import Papers.WP.Proof.Local.DisjointCarriers.ReferenceFixedSewingPhase
import Papers.WP.Proof.Local.DisjointCarriers.ReferencePantsGraphSeamIncidence
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutGraphGeneration
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCutAdjacentFrameSign
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSeamPhysicalPhase
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamRegluing

/-! The true actual seam and original chamber groups recover one literal
phase of the physical reference graph, with the same complete deck. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames

open WP.External WP.External.HyperbolicPacking WP.V5.GenuineChildCut
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.FN WP.V5.Local.Representation
open WP.V5.Local.BasedCarrier WP.Geometry.HyperbolicModel.ConvexDomain
open WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.Local.CosetUnfolding
open WP.V5.BoundaryRelabelProposal WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicBoundary
open GraphSeam

variable {n r : ℕ} {D : MulticurveCutData n r} {x : PositiveLengths r}
  {R : Fin D.components → CofiniteSurfaceGroup}
  {P : ∀ c, PeripheralSystem (R c).val (D.boundaryCount c)}
  {ρ : ∀ c, BorderedWP.MarkedRepresentation (P c) (D.boundaryLengths x.val c)}
  {τ : Fin r → ℝ} (F : ReferencePantsGraphFrames D x P ρ τ)
  (hPrim : ∀ e j, prescribedReferenceCuffDeck D x P ρ e j ^ F.sign e j =
    physicalAxisTranslation (F.frame e j) (x.val e))

variable (q : Fin D.components → PSL2)
  (Γ : SurfaceGroup) (cut : Fin r → PSLAxis Γ)
  (C : Fin D.components → Vertex Γ cut) (step wallDeck : Fin r → Deck Γ)

local notation "v₀[" e "]" => D.edgeVertex (e,0)
local notation "v₁[" e "]" => D.edgeVertex (e,1)
local notation "U[" c "]" => componentRegion Γ cut c
local notation "L[" e "]" => originalLiftedWall Γ cut e (wallDeck e)
local notation "c₀[" e "]" => componentAction Γ cut (step e) (C (v₀[e]))
local notation "c₁[" e "]" => C (v₁[e])

set_option maxHeartbeats 1700000 in
-- The original geometric cut and its generated matrix group share the same deck.
/-- An actual given parent with these original placed pieces and labelled
seam axes is recovered by its observed full real framing phases. The
result preserves every original stable letter and the total deck group. -/
theorem actual_inverse_reference_sewing
    (hs : IsSimpleCut Γ cut) (root : Fin D.components)
    (hLabel : Injective (downstairsComponent Γ cut ∘ C))
    (hCh : ∀ c, U[C c] = placedInterior (ρ := ρ) q c)
    (hGroup : ∀ c, Deck (componentSurface Γ cut (C c)) = (F.nativeAlgebra q).group c)
    (hWall : ∀ e, c₀[e] ≠ c₁[e] ∧ (L[e]).val ⊆ frontier U[c₀[e]] ∧ (L[e]).val ⊆ frontier U[c₁[e]])
    (hLeft : ∀ e, (fun z : ℍ => (step e : PSL2) • z) '' F.placedAxis q (e,0) = (L[e]).val)
    (hRight : ∀ e, F.placedAxis q (e,1) = (L[e]).val) :
    ∃ u : Fin r → ℝ, (∀ e, (F.withPhysicalPhase hPrim u).forward q e = (step e : PSL2)) ∧
      Deck Γ = generated ((F.withPhysicalPhase hPrim u).nativeAlgebra q) := by
  classical
  choose Q hQ using fun c : Fin D.components => QuotientGroup.mk_surjective (q c)
  have hQ' (c : Fin D.components) : project (Q c) = q c := hQ c
  let a (e : Fin r) := (q (v₁[e]))⁻¹ * (step e : PSL2) * q (v₀[e])
  have hAxes (e : Fin r) :
      (fun z : ℍ => a e • z) '' range (conjugateAxis (F.frame e 0)) =
        range (conjugateAxis (F.frame e 1)) := by
    apply (Homeomorph.smul (q (v₁[e]))).injective.image_injective
    change (fun z : ℍ => q (v₁[e]) • z) '' ((fun z : ℍ => a e • z) ''
        range (conjugateAxis (F.frame e 0))) = F.placedAxis q (e,1)
    rw [Set.image_image,hRight,← hLeft,placedAxis,Set.image_image]
    exact image_congr fun z _ => by
      change q (v₁[e]) • (a e • z) = (step e : PSL2) • (q (v₀[e]) • z)
      simp only [a,mul_smul,smul_inv_smul]
  have hOpp (e : Fin r) :
      ∃ z : ℍ, 0 < ((F.frame e 0)⁻¹ • z).re ∧ ((F.frame e 1)⁻¹ • (a e • z)).re < 0 := by
    let P := Q (v₁[e]) * F.frame e 1
    have hP (z : ℍ) : P⁻¹ • z = (F.frame e 1)⁻¹ • ((q (v₁[e]))⁻¹ • z) := by
      rw [← hQ']
      change (Q (v₁[e]) * F.frame e 1)⁻¹ • z = _
      rw [mul_inv_rev,mul_smul]
      change _ = (F.frame e 1)⁻¹ • ((project (Q (v₁[e])))⁻¹ • z)
      rw [← map_inv]
      rfl
    have hPLine : (L[e]).val = range (conjugateAxis P) := by
      rw [← hRight,placedAxis,← Set.range_comp]
      apply congrArg range
      funext t
      change q (v₁[e]) • (F.frame e 1 • axis t) = (Q (v₁[e]) * F.frame e 1) • axis t
      rw [← hQ',mul_smul]
      rfl
    have hSource (c : Fin D.components) {p : ℍ} (hp : p ∈ U[C c]) :
        (q c)⁻¹ • p ∈ CoreCover.coreDomain (ρ c).val.hom.range := by
      rw [hCh] at hp
      obtain ⟨w,hw,rfl⟩ := hp
      rw [inv_smul_smul]
      exact interior_subset hw
    have hPositive (p : ℍ) (hp : p ∈ U[c₁[e]]) : 0 ≤ (P⁻¹ • p).re := by
      rw [hP]
      exact F.inward e 1 _ (hSource (v₁[e]) hp)
    obtain ⟨p,hp,hNeg⟩ := actual_adjacent_chamber_has_opposite_frame_point Γ cut hs (L[e]) P hPLine
      (hWall e).1 (hWall e).2.1 (hWall e).2.2 hPositive
    rw [componentRegion_move] at hp
    obtain ⟨p₀,hp₀,rfl⟩ := hp
    let z := (q (v₀[e]))⁻¹ • p₀
    have hz : 0 ≤ ((F.frame e 0)⁻¹ • z).re := F.inward e 0 z (hSource (v₀[e]) hp₀)
    have hz' : 0 < ((F.frame e 0)⁻¹ • z).re := by
      by_contra! h
      have hZ := (frame_axis_iff (F.frame e 0) z).mpr (le_antisymm h hz)
      have hpa : p₀ ∈ F.placedAxis q (e,0) := by
        refine ⟨z,hZ,?_⟩
        change q (v₀[e]) • ((q (v₀[e]))⁻¹ • p₀) = p₀
        exact smul_inv_smul _ _
      exact disjoint_interior_frontier.le_bot ⟨(componentRegion_isOpen Γ cut (C (v₀[e]))).interior_eq.symm ▸ hp₀,
        (F.placedAxis_subset_chamber_frontiers q Γ cut C hCh (e,0)).1 hpa⟩
    refine ⟨z,hz',?_⟩
    rw [hP] at hNeg
    simpa only [a,z,mul_smul,smul_inv_smul] using hNeg
  have hPhase (e : Fin r) :
      ∃ v : ℝ, a e = oppositeSewingMotion (F.frame e 0) (F.frame e 1) v := by
    obtain ⟨v,hV,_,_,_⟩ := original_opposite_seam_has_exact_real_phase
      (F.frame e 0) (F.frame e 1) (a e) (hAxes e) (hOpp e)
    exact ⟨v,hV⟩
  choose u hU using hPhase
  have hMotion (e : Fin r) : (F.withPhysicalPhase hPrim u).motion e = a e := (hU e).symm
  have hStep (e : Fin r) : (F.withPhysicalPhase hPrim u).forward q e = (step e : PSL2) := by
    rw [forward,hMotion]
    dsimp only [a]
    group
  let J := (F.withPhysicalPhase hPrim u).nativeAlgebra q
  let H := generated J
  have hGroups (c : Fin D.components) : Deck (componentSurface Γ cut (C c)) = J.group c := hGroup c
  have hH : H ≤ Deck Γ := by
    unfold H GraphSeam.generated
    rw [Subgroup.closure_le]
    rintro g (⟨c,hc⟩ | ⟨⟨e,j⟩,rfl⟩)
    · have hg : g ∈ Deck (componentSurface Γ cut (C c)) := (hGroups c).symm ▸ hc
      exact subgroupPSL_le Γ (componentStabilizer Γ cut (C c)) hg
    · fin_cases j
      · change ((F.withPhysicalPhase hPrim u).forward q e)⁻¹ ∈ Deck Γ
        rw [hStep]
        exact (Deck Γ).inv_mem (step e).property
      · change (F.withPhysicalPhase hPrim u).forward q e ∈ Deck Γ
        rw [hStep]
        exact (step e).property
  let N := H.comap (Deck Γ).subtype
  have hN : N = ⊤ := actual_cut_graph_deck_generated Γ cut hs root C hLabel
    (fun e => v₀[e]) (fun e => v₁[e]) step wallDeck hWall N
    (fun c g hg => by
      have hg' : (g : PSL2) ∈ Deck (componentSurface Γ cut (C c)) := Subgroup.mem_map.mpr ⟨g,hg,rfl⟩
      exact (vertexInGenerated (A := J) c ⟨g,hGroups c ▸ hg'⟩).property)
    (fun e => by
      change (step e : PSL2) ∈ H
      rw [← hStep]
      exact (seamInGenerated (A := J) (e,1)).property)
  refine ⟨u,hStep,le_antisymm ?_ hH⟩
  intro g hg
  exact (hN.symm ▸ (Subgroup.mem_top _ : (⟨g,hg⟩ : Deck Γ) ∈ ⊤) : (⟨g,hg⟩ : Deck Γ) ∈ N)


end WP.V5.Stage1.DisjointCarriers.ReferencePantsGraphFrames
