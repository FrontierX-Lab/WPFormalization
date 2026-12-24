import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawCuspIncidence
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy

/-! The marked original WP window carries the same cusp labels even when
the reference, sewn parabolic and native catalog choose different
representatives or orientations. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.FN
open WP.V5.ActualCutFibre
open WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory
open WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps

/-- The original reference marking and the source's actual label identify
a transported sewn generator up to conjugacy and inversion in the actual
ambient deck group. -/
theorem original_wp_source_peripheral_conjugacy
    (Γ Δ : SurfaceGroup)
    (T : PSL2) (hT : (Deck Γ).map (MulAut.conj T).toMonoidHom = Deck Δ)
    (p : Deck Γ) (a : Deck Δ) (u : PSL2)
    (hMarked : ∃ b : Deck Γ,
      u = (b : PSL2) * (p : PSL2) * (b : PSL2)⁻¹ ∨
      u = (b : PSL2) * (p : PSL2)⁻¹ * (b : PSL2)⁻¹)
    (hSource : ∃ d : Deck Δ,
      (a : PSL2) = (d : PSL2) * (T * u * T⁻¹) * (d : PSL2)⁻¹ ∨
      (a : PSL2) = (d : PSL2) * (T * u * T⁻¹)⁻¹ * (d : PSL2)⁻¹) :
    pslConjugateOrInverse (conjugateDeckEquiv Γ Δ T hT p) a := by
  obtain ⟨b,hb⟩ := hMarked
  obtain ⟨d,hd⟩ := hSource
  let e := d * conjugateDeckEquiv Γ Δ T hT b
  refine ⟨e,?_⟩
  rcases hb with hb | hb <;> rcases hd with hd | hd
  · left
    apply Subtype.ext
    simp only [e,Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,hd,hb]
    group
  · right
    apply Subtype.ext
    simp only [e,Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,hd,hb]
    group
  · right
    apply Subtype.ext
    simp only [e,Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,hd,hb]
    group
  · left
    apply Subtype.ext
    simp only [e,Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,hd,hb]
    group

/-- Both original marking equalities identify the ambient native cusp
label with the piece containing the transported sewn peripheral generator. -/
theorem original_wp_source_cuspVertex_of_marking
    (Γ Δ : SurfaceGroup) (m : SL2Lift (Deck Δ))
    [DiscreteTopology m.group] [IsCancelSMul m.group ℍ]
    (T : PSL2) (hT : (Deck Γ).map (MulAut.conj T).toMonoidHom = Deck Δ)
    (K : Finset (Classes.Primitive m.group)) (z : ℍ)
    (hz : z ∈ cutOpen m.group K) (β : ParabolicCuspClass m.group)
    (p : Deck Γ) (u : PSL2)
    (hMarked : ∃ b : Deck Γ,
      u = (b : PSL2) * (p : PSL2) * (b : PSL2)⁻¹ ∨
      u = (b : PSL2) * (p : PSL2)⁻¹ * (b : PSL2)⁻¹)
    (hSource : ∃ d : Deck Δ,
      (m.equivalence (cuspClassPrimitive m.group β).val : PSL2) =
        (d : PSL2) * (T * u * T⁻¹) * (d : PSL2)⁻¹ ∨
      (m.equivalence (cuspClassPrimitive m.group β).val : PSL2) =
        (d : PSL2) * (T * u * T⁻¹)⁻¹ * (d : PSL2)⁻¹)
    (hPiece : T * (p : PSL2) * T⁻¹ ∈ Deck (cutSurface Δ m K z)) :
    GlobalFactory.cuspVertex m.group K β = factoryVertex m.group K z hz := by
  let a := cuspClassPrimitive m.group β
  obtain ⟨e,hE⟩ := original_wp_source_peripheral_conjugacy Γ Δ T hT p
    (m.equivalence a.val) u hMarked hSource
  let pT : PSL2 := T * (p : PSL2) * T⁻¹
  have hA : (m.equivalence a.val : PSL2) =
        (e : PSL2) * pT * (e : PSL2)⁻¹ ∨
      (m.equivalence a.val : PSL2) =
        (e : PSL2) * pT⁻¹ * (e : PSL2)⁻¹ := by
    rcases hE with hE | hE
    · left
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,pT] using
        congrArg Subtype.val hE
    · right
      simpa only [Subgroup.coe_mul,Subgroup.coe_inv,conjugateDeckEquiv_coe,pT] using
        congrArg Subtype.val hE
  let eRaw := m.equivalence.symm e⁻¹
  let a' := conjugateParabolic m.group a eRaw
  have ha' : (m.equivalence a'.val : PSL2) =
      (e : PSL2)⁻¹ * (m.equivalence a.val : PSL2) * (e : PSL2) := by
    change (m.equivalence (eRaw * a.val * eRaw⁻¹) : PSL2) = _
    simp only [eRaw,map_mul,map_inv,MulEquiv.apply_symm_apply,Subgroup.coe_mul,
      Subgroup.coe_inv,inv_inv]
  have hKeep : (m.equivalence a'.val : PSL2) ∈ Deck (cutSurface Δ m K z) := by
    rcases hA with hA | hA
    · rw [ha',hA,show (e : PSL2)⁻¹ * ((e : PSL2) * pT * (e : PSL2)⁻¹) * (e : PSL2) = pT by group]
      exact hPiece
    · rw [ha',hA,show (e : PSL2)⁻¹ * ((e : PSL2) * pT⁻¹ * (e : PSL2)⁻¹) * (e : PSL2) = pT⁻¹ by group]
      exact (Deck (cutSurface Δ m K z)).inv_mem hPiece
  obtain ⟨g,hg,he⟩ := (cutSurface_mem Δ m K z _).mp hKeep
  have hg' : g = a'.val := m.equivalence.injective (Subtype.ext he)
  have ha'G : (a'.val : SL(2,ℝ)) ∈ pieceGroup m.group K z :=
    Subgroup.mem_map.mpr ⟨a'.val,hg' ▸ hg,rfl⟩
  have hCl : (Quotient.mk (parabolicCuspSetoid m.group) a' : ParabolicCuspClass m.group) = β :=
    (conjugateParabolic_class m.group a eRaw).trans (Quotient.out_eq β)
  exact hCl ▸ original_cuspVertex_of_mem_pieceGroup m.group K z hz a' ha'G

end WP.V5.Stage1.DisjointCarriers
