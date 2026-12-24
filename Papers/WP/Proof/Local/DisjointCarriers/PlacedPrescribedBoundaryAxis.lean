import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.ActualNativeCutFibre.Conjugacy
import Papers.WP.Proof.Local.FullWordCut.AxisSets

/-! Each prescribed marked cuff gives its primitive axis in the actual
factory stabilizer after the same placement as its entire child. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BasedCarrier
open WP.V5.Local.WPSource WP.V5.GenuineChildCut WP.V5.Spectral.ConjugateExponentProof
open WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}
  (F : PrescribedGraphFrames W₀ D st x ρ τ)

/-- The original positive bordered peripheral generator has its original
primitive unit-speed axis after placement in the real cut holonomy. -/
theorem prescribed_cuff_primitive_axis_in_placed_group
    (e : Fin r) (j : Fin 2) (Λ : SurfaceGroup) (Q : PSL2)
    (hQ : (Deck (BorderedWP.markedImage (ρ (D.edgeVertex (e,j))))).map
      (MulAut.conj Q).toMonoidHom = Deck Λ) :
    let i := D.edgeVertex (e,j)
    let g := (pieceReference W₀ D st i).generator (prescribedCuffSlot D e j)
    let a : Deck (BorderedWP.markedImage (ρ i)) := ⟨(ρ i).val.hom g,⟨g,rfl⟩⟩
    ∃ b : PSLAxis Λ,
      b.deck = conjugateDeckEquiv (BorderedWP.markedImage (ρ i)) Λ Q hQ a ∧
      range b.axis = (Homeomorph.smul Q) '' range (conjugateAxis (F.frame e j)) := by
  intro i g a
  let ρᵢ := ρ i
  let J := BorderedWP.markedImage ρᵢ
  let E := conjugateDeckEquiv J Λ Q hQ
  let s := prescribedCuffSlot D e j
  have hLen : 0 < D.boundaryLengths x.val i s := by
    change 0 < D.boundaryLengths x.val (D.edgeVertex (e,j)) (prescribedCuffSlot D e j)
    rw [prescribedCuffSlot_length]
    exact x.property e
  obtain ⟨β,hβ,L,hL,hMove⟩ := ρᵢ.property.boundary_axial s hLen
  have hGen : (a : PSL2) = ρᵢ.val.hom ((pieceReference W₀ D st i).generator s) := rfl
  have hPrim (b : Deck J) (m : ℕ) (hm : 2 ≤ m) : b ^ m ≠ a := by
    intro h
    obtain ⟨d,hd⟩ := b.property
    have hd' : d ^ m = g := by
      apply ρᵢ.property.faithful
      rw [map_pow, hd]
      exact congrArg Subtype.val h
    exact ((pieceReference W₀ D st i).primitive s).2 d m hm hd'
  let γ (t : ℝ) : ℍ := Q • β t
  have hShift (t : ℝ) : (E a : PSL2) • γ t = γ (t + L) := by
    change (E a : PSL2) • (Q • β t) = Q • β (t + L)
    rw [conjugateDeckEquiv_coe,mul_smul,mul_smul,inv_smul_smul,hGen,hMove]
  let b : PSLAxis Λ :=
    { deck := E a
      axis := γ
      isometry := (isometry_smul ℍ Q).comp hβ
      period := L
      period_pos := hL
      translates := hShift
      primitive := by
        intro c m hm hc
        apply hPrim (E.symm c) m hm
        simpa only [map_pow,MulEquiv.symm_apply_apply] using congrArg E.symm hc }
  refine ⟨b,rfl,?_⟩
  have hRange : range β = range (conjugateAxis (F.frame e j)) := by
    have he := axisSet_eq_range _ β hβ L hL hMove
    exact he.symm.trans (F.axis_exact e j)
  change range ((Homeomorph.smul Q) ∘ β) = _
  rw [range_comp,hRange]

end WP.V5.Stage1.DisjointCarriers
