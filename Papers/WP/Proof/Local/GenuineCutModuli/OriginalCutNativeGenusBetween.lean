import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutNativeComponentsBetween
import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberMarkedGenus

/-! Native original components matched in different full real surfaces
have the same genus once their original boundary counts agree. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 780000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.CutTree

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Stage1.DisjointCarriers WP.V5.Local.MarkedReference
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut.GlobalFactory FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicCusps
open WP.Geometry.HyperbolicModel.FiniteCut (pieceDomain cutOpen)

private theorem original_factoryVertex_of_chosen_lift (Δ : Subgroup SL(2,ℝ))
    (U : Finset (Classes.Primitive Δ)) (v : Components Δ U) :
    factoryVertex Δ U (lift Δ U v) (lift_mem Δ U v) = v := by
  unfold factoryVertex
  have h : (⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection Δ (lift Δ U v),
      lift_mem Δ U v⟩ : complement Δ U) = representative Δ U v :=
    Subtype.ext (lift_project Δ U v)
  rw [h,representative_spec]

variable (Γ Λ : SurfaceGroup) {m : ℕ} (a : Fin m → PSLAxis Γ) (b : Fin m → PSLAxis Λ)
  (ha : IsSimpleCut Γ a) (hb : IsSimpleCut Λ b)
  (f : Deck Γ ≃* Deck Λ) (E : Vertex Γ a ≃ Vertex Λ b)
  (hE : ∀ (g : Deck Γ) (c : Vertex Γ a), E (componentAction Γ a g c) = componentAction Λ b (f g) (E c))
  (l : SL2Lift (Deck Γ)) (k : SL2Lift (Deck Λ))
  [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
  [DiscreteTopology k.group] [IsCancelSMul k.group ℍ]
  (hAreaL : WP.Geometry.HyperbolicModel.OrbitSurface.area l.group univ ≠ ⊤)
  (hAreaK : WP.Geometry.HyperbolicModel.OrbitSurface.area k.group univ ≠ ⊤)
local notation "α" => prescribedNativeTuple Γ l a
local notation "β" => prescribedNativeTuple Λ k b
local notation "U" => orderedCut l.group α
local notation "V" => orderedCut k.group β
local notation "hsU" => orderedCut_simple l.group α (prescribedNativeTuple_simple_disjoint Γ l a ha).2.1
local notation "hdU" => orderedCut_disjoint l.group α (prescribedNativeTuple_simple_disjoint Γ l a ha).2.2
local notation "hsV" => orderedCut_simple k.group β (prescribedNativeTuple_simple_disjoint Λ k b hb).2.1
local notation "hdV" => orderedCut_disjoint k.group β (prescribedNativeTuple_simple_disjoint Λ k b hb).2.2
local notation "T" => originalTransportedNativeVertexEquiv Γ Λ a b ha hb f E hE l k

/-- The chosen lifts of two matched native downstairs components are
related by the original deck marking followed by conjugation by one
actual ambient deck element. The same conjugation matches the subgroup
on the entire lifted plane. -/
theorem exists_originalTransportedNativeVertexEquiv_chosen_piece_lifts
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck Γ) (p : ℍ), G ((g : PSL2) • p) = (f g : PSL2) • G p)
    (v : Components l.group U) :
    let z := lift l.group U v
    let w := lift k.group V ((T) v)
    ∃ (d : Deck Λ) (L : FiniteCut.pieceGroup l.group U z ≃* FiniteCut.pieceGroup k.group V w),
      (∀ e : FiniteCut.pieceGroup l.group U z,
        k.equivalence ⟨(L e).val,FiniteCut.pieceGroup_le k.group V w (L e).property⟩ =
          d * f (l.equivalence ⟨e.val,FiniteCut.pieceGroup_le l.group U z e.property⟩) * d⁻¹) ∧
      ∀ (e : FiniteCut.pieceGroup l.group U z) (p : ℍ),
        (d : PSL2) • G ((e : SL(2,ℝ)) • p) =
          (L e : SL(2,ℝ)) • ((d : PSL2) • G p) := by
  let v' := (T) v
  let z := lift l.group U v
  let w := lift k.group V v'
  have hz : z ∈ FiniteCut.cutOpen l.group U := lift_mem l.group U v
  have hw : w ∈ FiniteCut.cutOpen k.group V := lift_mem k.group V v'
  have hzPsl : z ∈ CutTree.cutOpen Γ a := (prescribedNativeTuple_cutOpen Γ l a) ▸ hz
  have hwPsl : w ∈ CutTree.cutOpen Λ b := (prescribedNativeTuple_cutOpen Λ k b) ▸ hw
  let c : Vertex Γ a := .mk (⟨z,hzPsl⟩ : CutPoint Γ a)
  let c' : Vertex Λ b := .mk (⟨w,hwPsl⟩ : CutPoint Λ b)
  have hzC : z ∈ componentRegion Γ a c := ⟨hzPsl,rfl⟩
  have hwC : w ∈ componentRegion Λ b c' := ⟨hwPsl,rfl⟩
  obtain ⟨y,hy⟩ := componentRegion_nonempty Λ b (E c)
  let hy' := (prescribedNativeTuple_cutOpen Λ k b).symm ▸ hy.1
  have hY := originalTransportedNativeVertexEquiv_factoryVertex Γ Λ a b ha hb f E hE l k c z y hzC hy
  change (T) (factoryVertex l.group U z hz) = factoryVertex k.group V y hy' at hY
  rw [original_factoryVertex_of_chosen_lift l.group U v] at hY
  have hD₁ := originalNativeCutDownstairsVertexEquiv_factoryVertex Λ k b (E c) y hy
  have hD₂ := originalNativeCutDownstairsVertexEquiv_factoryVertex Λ k b c' w hwC
  change originalNativeCutDownstairsVertexEquiv Λ k b (factoryVertex k.group V y hy') = _ at hD₁
  change originalNativeCutDownstairsVertexEquiv Λ k b (factoryVertex k.group V w hw) = _ at hD₂
  rw [← hY] at hD₁
  rw [original_factoryVertex_of_chosen_lift k.group V v'] at hD₂
  obtain ⟨d,hd⟩ := (Classical.downstairs_component_orbit Λ b hb (E c) c').mp (hD₁.symm.trans hD₂)
  let E' := E.trans (componentAction Λ b d)
  let f' := f.trans (MulAut.conj d)
  let G' := G.trans (Homeomorph.smul (d : PSL2))
  have hE' (g : Deck Γ) (e : Vertex Γ a) :
      E' (componentAction Γ a g e) = componentAction Λ b (f' g) (E' e) := by
    change d • E (componentAction Γ a g e) = (d*f g*d⁻¹) • (d • E e)
    rw [hE,mul_smul,mul_smul,inv_smul_smul]
    rfl
  have hG' (g : Deck Γ) (p : ℍ) : G' ((g : PSL2) • p) = (f' g : PSL2) • G' p := by
    change (d : PSL2) • G ((g : PSL2) • p) = (((d*f g*d⁻¹ : Deck Λ) : PSL2)) • ((d : PSL2) • G p)
    simp only [hG,Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_smul]
  have hwE : w ∈ componentRegion Λ b (E' c) := by
    change w ∈ componentRegion Λ b (componentAction Λ b d (E c))
    rwa [hd]
  let L := originalTransportedNativePieceEquiv Γ Λ a b f' E' hE' l k c z w hzC hwE
  refine ⟨d,L,?_,?_⟩
  · intro e
    change k.equivalence (k.equivalence.symm
      (f' (l.equivalence ⟨e.val,FiniteCut.pieceGroup_le l.group U z e.property⟩))) = _
    exact k.equivalence.apply_symm_apply _
  · exact originalTransportedNativePieceEquiv_action Γ Λ a b f' E' hE' l k c z w hzC hwE G' hG'

/-- Genus of the exact original marked components follows from their
complete native piece groups and their total marked boundary counts. -/
theorem originalTransportedNativeVertexEquiv_genus_of_boundary_count
    (G : ℍ ≃ₜ ℍ) (hG : ∀ (g : Deck Γ) (z : ℍ), G ((g : PSL2) • z) = (f g : PSL2) • G z)
    (v : Components l.group U)
    (hCount : (bordered l.group U hAreaL hsU hdU v).cusps + (bordered l.group U hAreaL hsU hdU v).boundaries =
      (bordered k.group V hAreaK hsV hdV ((T) v)).cusps + (bordered k.group V hAreaK hsV hdV ((T) v)).boundaries) :
    (bordered l.group U hAreaL hsU hdU v).genus = (bordered k.group V hAreaK hsV hdV ((T) v)).genus := by
  let v' := (T) v
  let z := lift l.group U v
  let w := lift k.group V v'
  have hz : z ∈ FiniteCut.cutOpen l.group U := lift_mem l.group U v
  have hw : w ∈ FiniteCut.cutOpen k.group V := lift_mem k.group V v'
  obtain ⟨d,L,_,hAct⟩ := exists_originalTransportedNativeVertexEquiv_chosen_piece_lifts
    Γ Λ a b ha hb f E hE l k G hG v
  exact native_chamber_genus_eq_of_full_piece_marking l.group k.group U V hAreaL hAreaK hsU hdU hsV hdV z hz w hw
    (G.trans (Homeomorph.smul (d : PSL2))) L hAct hCount

end WP.V5.Local.CutTree
