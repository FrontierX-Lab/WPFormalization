import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedPantsRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalWallHomeomorphChambers

/-! A full real physical retwist retains the actual coarse chambers
of every prescribed subfamily, with the same graph-deck identification. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.BoundaryRelabelProposal GraphSeam
open WP.Geometry.HyperbolicModel.Axial

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r} {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ,PSL2))

local notation "X" => (Fin r → ℝ)
local notation "Q[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra Q[s])
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" s ";" e ";" a "]" => (q (V[e]) s • conjugateAxis (F.frame e.1 e.2) a)

/-- The original coaxial phase homeomorphism identifies any genuine
retained ordered subfamily and its actual PSL chamber stabilizers. -/
theorem actual_prescribed_chamber_retwist_subfamily
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1) (s t : X)
    (Γ Λ : SurfaceGroup) (c₀ : Fin r → PSLAxis Γ) (c₁ : Fin r → PSLAxis Λ)
    (hΓ : Deck Γ = generated J[s]) (hΛ : Deck Λ = generated J[t])
    (hA : ∀ e, range (c₀ e).axis = (F[s]).placedAxis Q[s] (e,1))
    (hB : ∀ e, range (c₁ e).axis = (F[t]).placedAxis Q[t] (e,1))
    {k : ℕ} (ι : Fin k → Fin r) :
    let E := (MulEquiv.subgroupCongr hΓ).trans
      ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hΛ.symm))
    ∃ (H : ℍ ≃ₜ ℍ) (K : Vertex Γ (c₀ ∘ ι) ≃ Vertex Λ (c₁ ∘ ι)),
      IsotopicToIdentity H ∧
      (∀ (g : Deck Γ) (z : ℍ), H ((g : PSL2) • z) = (E g : PSL2) • H z) ∧
      (∀ i, H '' range (c₀ i).axis = range (c₁ i).axis) ∧
      (∀ i x y, x ∈ range (c₀ i).axis → y ∈ range (c₀ i).axis → dist (H x) (H y) = dist x y) ∧
      (∀ v, H '' componentRegion Γ (c₀ ∘ ι) v = componentRegion Λ (c₁ ∘ ι) (K v)) ∧
      ∀ v, (componentStabilizer Γ (c₀ ∘ ι) v).map E.toMonoidHom =
        componentStabilizer Λ (c₁ ∘ ι) (K v) := by
  dsimp only
  let E := (MulEquiv.subgroupCongr hΓ).trans
      ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hΛ.symm))
  obtain ⟨H,hI,hEquiv,hPhase⟩ := F.actual_prescribed_chamber_retwist_wall_marking q root hPaths hRoot s t
  have hAct (g : Deck Γ) (z : ℍ) : H ((g : PSL2) • z) = (E g : PSL2) • H z :=
    hEquiv (MulEquiv.subgroupCongr hΓ g) z
  have hWall (i : Fin r) : H '' range (c₀ i).axis = range (c₁ i).axis := by
    have hA' : range (c₀ i).axis = range (fun a : ℝ => L[s;(i,1);a]) := by
      rw [hA,placedAxis,←range_comp]
      rfl
    have hB' : range (c₁ i).axis = range (fun a : ℝ => L[t;(i,1);a]) := by
      rw [hB,placedAxis,←range_comp]
      rfl
    rw [hA',hB']
    let d := t i-s i
    have hR (a : ℝ) : H L[s;(i,1);a] = L[t;(i,1);(a+d)] := by
      have h₁ : (1 : Fin 2) ≠ 0 := by decide
      simpa only [d,h₁,ite_false] using hPhase (i,1) a
    ext z
    constructor
    · rintro ⟨_,⟨a,rfl⟩,rfl⟩
      exact ⟨a+d,(hR a).symm⟩
    · rintro ⟨a,rfl⟩
      refine ⟨L[s;(i,1);(a-d)],mem_range_self (a-d),?_⟩
      rw [hR,sub_add_cancel]
  obtain ⟨K,_,hK,hStab⟩ := original_wall_homeomorph_chambers_and_stabilizers c₀ c₁ H E hAct hWall ι
  refine ⟨H,K,hI,hAct,hWall,?_,hK,hStab⟩
  intro i x y hx hy
  have hS : range (c₀ i).axis = range (fun a : ℝ => L[s;(i,1);a]) := by
    rw [hA,placedAxis,←range_comp]
    rfl
  rw [hS] at hx hy
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  rw [hPhase (i,1) x,hPhase (i,1) y,(isometry_smul ℍ (q (V[(i,1)]) t)).dist_eq,
    (isometry_conjugateAxis (F.frame i 1)).dist_eq,(isometry_smul ℍ (q (V[(i,1)]) s)).dist_eq,
    (isometry_conjugateAxis (F.frame i 1)).dist_eq]
  simp only [Real.dist_eq,add_sub_add_right_eq_sub]

#print axioms actual_prescribed_chamber_retwist_subfamily

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
