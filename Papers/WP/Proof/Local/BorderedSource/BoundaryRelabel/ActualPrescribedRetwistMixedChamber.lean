import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedChamberRetwistSubfamily
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedChamberRetwistParabolics
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCofiniteChamberPeriodicEnds

/-! Original mixed marked chambers persist through the full prescribed
physical retwist of their cofinite parent. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal GraphSeam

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

/-- For any retained ordered subfamily, the original mixed marked
holonomy remains admissible under the same graph deck transport. -/
theorem actual_prescribed_retwist_retains_mixed_chamber
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1) (s t : X)
    (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val) (P₀ : PeripheralSystem Γ₀.val n)
    (hDeck₀ : Deck Γ₀.val = generated J[s]) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (hAxis₀ : ∀ i, range (cut₀ i).axis = (F[s]).placedAxis Q[s] (i,1))
    (hP₀ : ∀ j, (P₀.generator j : PSL2) = placedCuspDeck (ρ := ρ) Q[s] j)
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (c : Vertex Γ₀.val (cut₀ ∘ ι))
    (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c)) :
    ∃ (Γ₁ : CofiniteSurfaceGroup) (cut₁ : Fin r → PSLAxis Γ₁.val) (P₁ : PeripheralSystem Γ₁.val n)
      (hDeck₁ : Deck Γ₁.val = generated J[t]),
      IsSimpleCut Γ₁.val cut₁ ∧
      (∀ i, (cut₁ i).period = x.val i ∧ range (cut₁ i).axis = (F[t]).placedAxis Q[t] (i,1)) ∧
      (∀ j, (P₁.generator j : PSL2) = placedCuspDeck (ρ := ρ) Q[t] j) ∧
      let E := (MulEquiv.subgroupCongr hDeck₀).trans
        ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hDeck₁.symm))
      BorderedWP.MixedAdmissible P L
        (transportedCoarseChamberRepresentation (cut₀ ∘ ι) c ρ₀ hGroup E) := by
  have hPt (a b : Fin D.components) : ∃ w : Word J[t] a b, w.eval = 1 := by
    obtain ⟨p,hp⟩ := hPaths a b
    refine ⟨F.continuousRetwistWordAt q t p,?_⟩
    rw [continuousRetwistWordAt_eval,hp,map_one]
  have hR : q root t = 1 :=
    congrArg (fun a : C(Fin r → ℝ,PSL2) => a t) hRoot
  obtain ⟨Γ₁,cut₁,hDeck₁,_,_,hSimple₁,hCut,_,P₁,_,hP₁⟩ :=
    (F[t]).actual_cofinite_parent_marked_geometry Q[t] (original_childCuffAtlas (ρ := ρ)) root hR hPt
  let E := (MulEquiv.subgroupCongr hDeck₀).trans
    ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hDeck₁.symm))
  have hAxis₁ : ∀ i, range (cut₁ i).axis = (F[t]).placedAxis Q[t] (i,1) := fun i => (hCut i).2.1
  obtain ⟨H,K,hH,hAct,_,hArc,hC,hStab⟩ :=
    F.actual_prescribed_chamber_retwist_subfamily q root hPaths hRoot s t Γ₀.val Γ₁.val cut₀ cut₁
      hDeck₀ hDeck₁ hAxis₀ hAxis₁ ι
  obtain ⟨_,hCusp⟩ := F.actual_prescribed_chamber_retwist_parabolics q root hPaths s t Γ₀.val Γ₁.val P₀ P₁
    hDeck₀ hDeck₁ hP₀ hP₁
  have hRestrict {Γ : SurfaceGroup} (cut : Fin r → PSLAxis Γ) (h : IsSimpleCut Γ cut) :
      IsSimpleCut Γ (cut ∘ ι) :=
    ⟨fun i => h.1 (ι i),fun i j hij => h.2 (ι i) (ι j) (hι.ne hij)⟩
  refine ⟨Γ₁,cut₁,P₁,hDeck₁,hSimple₁,fun i => ⟨(hCut i).1,hAxis₁ i⟩,hP₁,?_⟩
  exact original_mixed_cofinite_chamber_retains_admissibility (cut₀ ∘ ι) (cut₁ ∘ ι) c (K c)
    ρ₀ hGroup E (hRestrict cut₀ hSimple₀) (hRestrict cut₁ hSimple₁) (hStab c) H hH hAct (hC c)
    hCusp (fun i => hArc (ι i))

#print axioms actual_prescribed_retwist_retains_mixed_chamber

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
