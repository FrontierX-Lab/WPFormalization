import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphFrames
import Papers.WP.Proof.Local.CutTree.WallDeckAction
import Papers.WP.Proof.Geometry.HyperbolicNormalizer
import Papers.WP.Proof.Geometry.ActualCarrierInterior.Shift
import Mathlib.Topology.ContinuousMap.Algebra

/-! Vary the real sewing displacement with one fixed inward frame at both
ends of every original edge, retaining the actual cyclic gluing relation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.RootedHolonomy.PositiveFrame WP.V5.Local.BasedCarrier
open WP.RandomGeometry.PlanarCut GraphSeam
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicThin
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicCollar

private def sewingTranslation (Q : SL(2,ℝ)) (u : ℝ) : PSL2 :=
  project (Q * diagonal u * Q⁻¹)

private theorem sewingTranslation_smul (Q : SL(2,ℝ)) (u : ℝ) (z : ℍ) :
    sewingTranslation Q u • z = Q • (diagonal u • (Q⁻¹ • z)) := by
  change (Q * diagonal u * Q⁻¹) • z = _
  simp only [mul_smul]

private theorem sewingTranslation_axis (Q : SL(2,ℝ)) (u t : ℝ) :
    sewingTranslation Q u • conjugateAxis Q t = conjugateAxis Q (t+u) := by
  rw [sewingTranslation_smul]
  simp only [conjugateAxis,inv_smul_smul,diagonal_axis]

private theorem sewingTranslation_re (Q : SL(2,ℝ)) (u : ℝ) (z : ℍ) :
    (Q⁻¹ • (sewingTranslation Q u • z)).re = Real.exp u * (Q⁻¹ • z).re := by
  rw [sewingTranslation_smul,inv_smul_smul,diagonal_smul,UpperHalfPlane.pos_real_re]

private theorem sewingTranslation_commute
    (Γ : SurfaceGroup) (Q : SL(2,ℝ)) (b : Deck Γ)
    (hb : ∀ t, (b : PSL2) • conjugateAxis Q t ∈ range (conjugateAxis Q)) (u : ℝ) :
    Commute (sewingTranslation Q u) (b : PSL2) := by
  obtain ⟨A,hA⟩ := QuotientGroup.mk_surjective (b : PSL2)
  change project A = (b : PSL2) at hA
  let M := Q⁻¹ * A * Q
  let _ := WP.V5.Local.UniformPrimitiveProof.free_psl_of_discrete_torsionFree
    Γ.val.group Γ.property.2
  have htA : 2 ≤ |Matrix.trace A.val| := by
    apply abs_trace_ge_two_of_free Γ.val.group A
    change project A ∈ Γ.val.group
    rw [hA]
    exact b.property
  have ht : 2 ≤ |Matrix.trace M.val| := by
    have he := trace_conjugate A Q⁻¹
    simp only [inv_inv] at he
    exact he.symm ▸ htA
  have hz (t : ℝ) : (M • axis t).re = 0 := by
    obtain ⟨s,hs⟩ := hb t
    rw [← hA] at hs
    change Q • axis s = A • (Q • axis t) at hs
    have he : M • axis t = axis s := by
      simpa only [M,mul_smul,inv_smul_smul] using
        (congrArg (fun z : ℍ => Q⁻¹ • z) hs).symm
    rw [he,axis_re]
  have hOff := WP.V5.Stage1.CarrierInterior.offDiagonal_zero_of_preserves_axis M ht hz
  have hDiag : Commute (diagonal u) M :=
    commute_diagonal_matrices _ _ (by constructor <;> simp [diagonal_val]) hOff
  rw [← hA]
  unfold sewingTranslation
  apply Commute.map
  change (Q * diagonal u * Q⁻¹) * A = A * (Q * diagonal u * Q⁻¹)
  calc
    _ = Q * (diagonal u * M) * Q⁻¹ := by dsimp only [M]; group
    _ = Q * (M * diagonal u) * Q⁻¹ := by rw [hDiag.eq]
    _ = _ := by dsimp only [M]; group

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

namespace PrescribedGraphFrames

variable (F : PrescribedGraphFrames W₀ D st x ρ τ)

private theorem seamShift_commutes (e : Fin r) (u : ℝ) :
    Commute (sewingTranslation (F.frame e 1) u) (prescribedCuffDeck W₀ D st x ρ e 1) := by
  let c := D.edgeVertex (e,1)
  let Γ := BorderedWP.markedImage (ρ c)
  let b : Deck Γ := ⟨prescribedCuffDeck W₀ D st x ρ e 1,_,rfl⟩
  have hp : 0 < D.boundaryLengths x.val c (prescribedCuffSlot D e 1) :=
    (prescribedCuffSlot_length D x e 1).symm ▸ x.property e
  obtain ⟨p,hI,T,hT,hp⟩ := (ρ c).property.boundary_axial (prescribedCuffSlot D e 1) hp
  have hRange : range p = range (conjugateAxis (F.frame e 1)) :=
    (axisSet_eq_range _ p hI T hT hp).symm.trans (F.axis_exact e 1)
  apply sewingTranslation_commute Γ (F.frame e 1) b _ u
  intro t
  obtain ⟨s,hs⟩ := hRange.symm ▸ mem_range_self t
  change prescribedCuffDeck W₀ D st x ρ e 1 • conjugateAxis (F.frame e 1) t ∈ _
  rw [← hs]
  change ((ρ c).val.hom ((pieceReference W₀ D st c).generator (prescribedCuffSlot D e 1))) • p s ∈ _
  rw [hp,← hRange]
  exact mem_range_self _

/-- Adding any real displacement to each original seam is an actual
retwist in one fixed frame, and preserves each signed primitive cuff action. -/
def physicalRetwist (u : Fin r → ℝ) : PrescribedGraphFrames W₀ D st x ρ (τ+u) where
  frame := F.frame
  sign := F.sign
  motion e := sewingTranslation (F.frame e 1) (u e) * F.motion e
  sign_valid := F.sign_valid
  axis_exact := F.axis_exact
  inward := F.inward
  twist e t := by
    rw [mul_smul,F.twist,sewingTranslation_axis]
    congr 1
    change τ e - t + u e = τ e + u e - t
    ring
  period e k := by
    let b := prescribedCuffDeck W₀ D st x ρ e 1
    let d := sewingTranslation (F.frame e 1) (u e)
    let a := (prescribedCuffDeck W₀ D st x ρ e 0 ^ F.sign e 0) ^ k
    have hComm : Commute d ((b ^ F.sign e 1) ^ (-k)) :=
      ((F.seamShift_commutes e (u e)).zpow_right (F.sign e 1)).zpow_right (-k)
    calc
      _ = d * (F.motion e * a * (F.motion e)⁻¹) * d⁻¹ := by
        change (d * F.motion e) * a * (d * F.motion e)⁻¹ = _
        group
      _ = _ := by
        change d * (F.motion e * a * (F.motion e)⁻¹) * d⁻¹ = (b ^ F.sign e 1) ^ (-k)
        have he : F.motion e * a * (F.motion e)⁻¹ = (b ^ F.sign e 1) ^ (-k) := F.period e k
        rw [he,hComm.eq,mul_inv_cancel_right]
  negative_crossing e z := by
    rw [mul_smul,sewingTranslation_re,F.negative_crossing]
    exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).symm
  positive_crossing e z := by
    rw [mul_smul,sewingTranslation_re,F.positive_crossing]
    exact (smul_neg_iff_of_pos_left (Real.exp_pos _)).symm

private theorem continuous_sewingDiagonal : Continuous diagonal := by
  apply continuous_induced_rng.mpr
  apply continuous_matrix
  intro i j
  have hE : Continuous (fun t : ℝ => Real.exp (t/2)) :=
    Real.continuous_exp.comp (continuous_id.div_const 2)
  change Continuous (fun t : ℝ => (diagonal t).val i j)
  simp_rw [diagonal_val]
  fin_cases i <;> fin_cases j
  · exact hE
  · exact continuous_const
  · exact continuous_const
  · exact hE.inv₀ fun _ => Real.exp_ne_zero _

/-- With lengths and marked pieces fixed, the whole original sewing
motion depends continuously on the actual real twist vector. -/
theorem continuous_physicalRetwist_motion (e : Fin r) :
    Continuous fun u : Fin r → ℝ => (F.physicalRetwist u).motion e := by
  change Continuous (fun u : Fin r → ℝ =>
    project (F.frame e 1 * diagonal (u e) * (F.frame e 1)⁻¹) * F.motion e)
  have hEval : Continuous (fun u : Fin r → ℝ => u e) := continuous_apply e
  have hProject : Continuous (project : SL(2,ℝ) → PSL2) := QuotientGroup.continuous_mk
  exact (hProject.comp ((continuous_const.mul (continuous_sewingDiagonal.comp hEval)).mul
    continuous_const)).mul continuous_const

/-- A single labelled tree places the fixed marked pieces continuously for
all twist vectors, retaining the original identity-evaluating tree routes. -/
theorem continuous_physicalRetwist_placement (hc : D.ConnectedWithin Finset.univ)
    (root : Fin D.components) :
    ∃ q : Fin D.components → C(Fin r → ℝ,PSL2), q root = 1 ∧
      ∀ u : Fin r → ℝ, ∀ a b : Fin D.components,
        ∃ v : Word ((F.physicalRetwist u).nativeAlgebra (fun j => q j u)) a b, v.eval = 1 := by
  let M (e : Fin r) : C(Fin r → ℝ,PSL2) :=
    ⟨fun u => (F.physicalRetwist u).motion e,F.continuous_physicalRetwist_motion e⟩
  obtain ⟨T,_hT,ht,label,q,hLabel,hRoot,hq⟩ :=
    labelled_spanning_tree_placement_of_group D hc root M
  refine ⟨q,hRoot,?_⟩
  intro u
  let p (c : Fin D.components) : PSL2 := q c u
  let A := (F.physicalRetwist u).nativeAlgebra p
  apply actual_spanning_tree_identity_words D A (fun _ => rfl) (fun _ => rfl)
    T ht label hLabel
  intro e j
  have hMove : p (D.edgeVertex (label e,1)) * (F.physicalRetwist u).motion (label e) =
      p (D.edgeVertex (label e,0)) := congrArg (fun v : C(Fin r → ℝ,PSL2) => v u) (hq e)
  have hF : (F.physicalRetwist u).forward p (label e) = 1 := by
    simp only [forward,hMove,mul_inv_cancel]
  fin_cases j <;> simp [A,nativeAlgebra,directed,hF]

#print axioms physicalRetwist
#print axioms continuous_physicalRetwist_motion
#print axioms continuous_physicalRetwist_placement

end PrescribedGraphFrames
end WP.V5.Stage1.DisjointCarriers
