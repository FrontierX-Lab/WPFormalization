import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualPrescribedRetwistMixedChamber
import Papers.WP.Proof.Local.SupportConjugation.Axes
import Papers.WP.Proof.Local.BorderedSource.SingletonCutShoreTransport

/-! The literal mixed chamber persists even when the original chosen
upstairs waists use arbitrary deck translates of the prescribed ones. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
open Set Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.Local.CutNielsen WP.V5.BoundaryRelabelProposal GraphSeam
open WP.V5.Local.BorderedSource (pslAxisTrace_eq_of_conjugateOrInverse)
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

private theorem original_cofinite_same_deck (Γ Λ : CofiniteSurfaceGroup)
    (h : Deck Γ.val = Deck Λ.val) : Γ = Λ := by
  apply Subtype.ext
  apply Subtype.ext
  apply congrArg SubgroupState.mk
  apply ClosedSubgroup.ext
  exact congrArg SetLike.coe h

/-- Every actual marked retained chamber stays in the same mixed
slice under the literal physical retwist, for any original lifts. -/
theorem actual_prescribed_retwist_retains_mixed_chamber_of_translated_waists
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1) (s t : X)
    (Γ₀ : CofiniteSurfaceGroup) (cut₀ : Fin r → PSLAxis Γ₀.val)
    (hDeck₀ : Deck Γ₀.val = generated J[s]) (hSimple₀ : IsSimpleCut Γ₀.val cut₀)
    (d : Fin r → Deck Γ₀.val)
    (hAxis₀ : ∀ i, (fun p : ℍ => (d i : PSL2) • p) '' range (cut₀ i).axis = (F[s]).placedAxis Q[s] (i,1))
    {k n₀ : ℕ} {R : CofiniteSurfaceGroup} {P : PeripheralSystem R.val n₀} {L : Fin n₀ → ℝ}
    (ι : Fin k → Fin r) (hι : Injective ι) (c : Vertex Γ₀.val (cut₀ ∘ ι))
    (ρ₀ : BorderedWP.MarkedRepresentation P L)
    (hGroup : ρ₀.val.hom.range = Deck (componentSurface Γ₀.val (cut₀ ∘ ι) c)) :
    ∃ (Γ₁ : CofiniteSurfaceGroup) (hDeck₁ : Deck Γ₁.val = generated J[t]),
      let E := (MulEquiv.subgroupCongr hDeck₀).trans
        ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hDeck₁.symm))
      BorderedWP.MixedAdmissible P L
        (transportedCoarseChamberRepresentation (cut₀ ∘ ι) c ρ₀ hGroup E) := by
  have hPt (u : X) (a b : Fin D.components) : ∃ w : Word J[u] a b, w.eval = 1 := by
    obtain ⟨p,hp⟩ := hPaths a b
    refine ⟨F.continuousRetwistWordAt q u p,?_⟩
    rw [continuousRetwistWordAt_eval,hp,map_one]
  have hR (u : X) : q root u = 1 := congrArg (fun a : C(Fin r → ℝ,PSL2) => a u) hRoot
  have hAtlas := original_childCuffAtlas (ρ := ρ)
  obtain ⟨Γs,_,hDs,_,_,_,_,_,P₀,_,hP₀⟩ :=
    (F[s]).actual_cofinite_parent_marked_geometry Q[s] hAtlas root (hR s) (hPt s)
  have hSame : Γs = Γ₀ := original_cofinite_same_deck Γs Γ₀ (hDs.trans hDeck₀.symm)
  subst Γs
  obtain ⟨Γ₁,a,hDeck₁,_,_,hSimple₁,hA,_,P₁,_,hP₁⟩ :=
    (F[t]).actual_cofinite_parent_marked_geometry Q[t] hAtlas root (hR t) (hPt t)
  let E := (MulEquiv.subgroupCongr hDeck₀).trans
    ((F.continuousRetwistBetween q root hPaths s t).trans (MulEquiv.subgroupCongr hDeck₁.symm))
  let cut₁ (i : Fin r) := WP.V5.Local.SupportConjugation.conjugateAxis Γ₁.val (E (d i))⁻¹ (a i)
  obtain ⟨H,hH,hEquiv,hPhase⟩ := F.actual_prescribed_chamber_retwist_wall_marking q root hPaths hRoot s t
  have hAct (g : Deck Γ₀.val) (z : ℍ) : H ((g : PSL2) • z) = (E g : PSL2) • H z :=
    hEquiv (MulEquiv.subgroupCongr hDeck₀ g) z
  have hPlaced (u : X) (i : Fin r) : (F[u]).placedAxis Q[u] (i,1) = range (fun v : ℝ => L[u;(i,1);v]) := by
    rw [placedAxis,←range_comp]
    rfl
  have hP (i : Fin r) (v : ℝ) : H L[s;(i,1);v] = L[t;(i,1);(v + (t i - s i))] := by
    simpa only [show (1 : Fin 2) ≠ 0 by decide,ite_false] using hPhase (i,1) v
  have hMap (i : Fin r) : H '' (F[s]).placedAxis Q[s] (i,1) = (F[t]).placedAxis Q[t] (i,1) := by
    rw [hPlaced,hPlaced]
    ext y
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v+(t i-s i),(hP i v).symm⟩
    · rintro ⟨v,rfl⟩
      refine ⟨L[s;(i,1);(v-t i+s i)],mem_range_self _,?_⟩
      rw [hP,show v-t i+s i+(t i-s i) = v by ring]
  have hRange (i : Fin r) :
      range (cut₁ i).axis = (fun z : ℍ => (E (d i) : PSL2)⁻¹ • z) '' range (a i).axis := by
    rw [←range_comp]
    rfl
  have hWall (i : Fin r) : H '' range (cut₀ i).axis = range (cut₁ i).axis := by
    let p : PSL2 := E (d i)
    apply (isometry_smul ℍ p).injective.image_injective
    rw [hRange,image_image,image_image]
    have he : (fun a : ℍ => p • (p⁻¹ • a)) = id := funext fun a => smul_inv_smul p a
    change (fun a : ℍ => p • H a) '' range (cut₀ i).axis = (fun a : ℍ => p • (p⁻¹ • a)) '' range (a i).axis
    rw [he,image_id, (hA i).2.1,←hMap,←hAxis₀,image_image]
    exact image_congr fun a _ => (hAct (d i) a).symm
  have hArc (i : Fin r) (y z : ℍ) (hy : y ∈ range (cut₀ i).axis) (hz : z ∈ range (cut₀ i).axis) :
      dist (H y) (H z) = dist y z := by
    have hy' : (d i : PSL2) • y ∈ range (fun v : ℝ => L[s;(i,1);v]) := by
      rw [←hPlaced,←hAxis₀]
      exact mem_image_of_mem _ hy
    have hz' : (d i : PSL2) • z ∈ range (fun v : ℝ => L[s;(i,1);v]) := by
      rw [←hPlaced,←hAxis₀]
      exact mem_image_of_mem _ hz
    obtain ⟨r,hr⟩ := hy'
    obtain ⟨s',hs'⟩ := hz'
    calc
      dist (H y) (H z) = dist (H ((d i : PSL2) • y)) (H ((d i : PSL2) • z)) := by
        rw [hAct,hAct,(isometry_smul ℍ (E (d i) : PSL2)).dist_eq]
      _ = dist ((d i : PSL2) • y) ((d i : PSL2) • z) := by
        rw [←hr,←hs',hP,hP,(isometry_smul ℍ (q (V[(i,1)]) t)).dist_eq,
          (isometry_conjugateAxis (F.frame i 1)).dist_eq,(isometry_smul ℍ (q (V[(i,1)]) s)).dist_eq,
          (isometry_conjugateAxis (F.frame i 1)).dist_eq]
        simp [Real.dist_eq]
      _ = dist y z := (isometry_smul ℍ (d i : PSL2)).dist_eq y z
  have hCut : IsSimpleCut Γ₁.val cut₁ := by
    refine ⟨?_,fun i j hij => ?_⟩
    · intro i v hv w hw he
      apply hSimple₁.1 i hv hw
      change projection Γ₁.val ((E (d i) : Deck Γ₁.val)⁻¹ • (a i).axis v) =
        projection Γ₁.val ((E (d i) : Deck Γ₁.val)⁻¹ • (a i).axis w) at he
      simpa only [projection_smul] using he
    · have hT (i : Fin r) : pslAxisTrace Γ₁.val (cut₁ i) = pslAxisTrace Γ₁.val (a i) :=
        pslAxisTrace_eq_of_conjugateOrInverse (a i) (cut₁ i) ⟨(E (d i))⁻¹,Or.inl rfl⟩
      rw [hT,hT]
      exact hSimple₁.2 i j hij
  obtain ⟨C,_,hC,hStab⟩ := original_wall_homeomorph_chambers_and_stabilizers
    cut₀ cut₁ H E hAct hWall ι
  obtain ⟨_,hCusp⟩ := F.actual_prescribed_chamber_retwist_parabolics q root hPaths
    s t Γ₀.val Γ₁.val P₀ P₁ hDeck₀ hDeck₁ hP₀ hP₁
  have hRestrict {Γ : SurfaceGroup} (cut : Fin r → PSLAxis Γ) (h : IsSimpleCut Γ cut) :
      IsSimpleCut Γ (cut ∘ ι) :=
    ⟨fun i => h.1 (ι i),fun i j hij => h.2 (ι i) (ι j) (hι.ne hij)⟩
  refine ⟨Γ₁,hDeck₁,?_⟩
  exact original_mixed_cofinite_chamber_retains_admissibility (cut₀ ∘ ι) (cut₁ ∘ ι) c (C c)
    ρ₀ hGroup E (hRestrict cut₀ hSimple₀) (hRestrict cut₁ hCut) (hStab c) H hH hAct (hC c)
    hCusp (fun i => hArc (ι i))

#print axioms actual_prescribed_retwist_retains_mixed_chamber_of_translated_waists

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
