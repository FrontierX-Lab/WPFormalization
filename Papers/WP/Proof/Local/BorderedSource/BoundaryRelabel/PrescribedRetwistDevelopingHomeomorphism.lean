import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousRetwistMarkedGenerators
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetwistChamberGerms
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RetwistDirectedClosedCrossings
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ClosedSeamHomeomorphism

/-! The closed marked native piece maps can be assembled on the full
developed plane using the prescribed graph words and their real twist
parameters. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.Geometry.HyperbolicModel.Axial GraphSeam

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {A : HyperbolicCurveGeometry.{u,v,w} G} {B : AmbientRealization A}
  {hc : CompleteAmbient B} {S : SourceBundle B hc} {W₀ : ClassicalWPSource S}
  {n r : ℕ} {D : MulticurveCutData n r} {st : ∀ c, Stable (D.genus c) (D.boundaryCount c)}
  {x : PositiveLengths r}
  {ρ : ∀ c, PieceRepresentation W₀ D st x.val c} {τ : Fin r → ℝ}

variable (F : PrescribedGraphFrames W₀ D st x ρ τ) (q : Fin D.components → C(Fin r → ℝ, PSL2))

local notation "X" => (Fin r → ℝ)
local notation "Q[" s "]" => (fun c => q c s)
local notation "F[" s "]" => (F.physicalRetwist s)
local notation "J[" s "]" => ((F[s]).nativeAlgebra Q[s])
local notation "P[" s "]" => ((F[s]).nativeGeometry Q[s])
local notation "K[" s ";" c "]" => closure ((P[s]).interior c)
local notation "V[" e "]" => D.edgeVertex e
local notation "L[" s ";" e ";" a "]" => (q (V[e]) s • conjugateAxis (F.frame e.1 e.2) a)
local notation "B[" s ";" c ";" a "]" => (q c s * a * (q c s)⁻¹)

/-- Data of actual placed closed piece maps with the literal original
vertex group and the physical shifts of both directed seam sides. -/
structure ClosedRetwistPieceMaps (s t : X) (M : Fin D.components → ℍ → ℍ) : Prop where
  continuous : ∀ c, ContinuousOn (M c) K[s;c]
  mapsTo : ∀ c, MapsTo (M c) K[s;c] K[t;c]
  vertex : ∀ (c : Fin D.components) (a : (ρ c).val.hom.range) (z : ℍ), z ∈ K[s;c] →
    M c (B[s;c;a.val] • z) = B[t;c;a.val] • M c z
  sideZero : ∀ (e : Fin r) (a : ℝ), M (V[(e,0)]) L[s;(e,0);a] = L[t;(e,0);a]
  sideOne : ∀ (e : Fin r) (a : ℝ), M (V[(e,1)]) L[s;(e,1);a] = L[t;(e,1);(a+t e-s e)]

variable (root : Fin D.components)
  (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)

local notation "m[" s ";" t "]" => F.continuousRetwistBetween q root hPaths s t

include hPaths in
private theorem native_retwist_identity_paths (s : X) (a b : Fin D.components) :
    ∃ w : Word J[s] a b, w.eval = 1 := by
  obtain ⟨p,hp⟩ := hPaths a b
  refine ⟨F.continuousRetwistWordAt q s p,?_⟩
  rw [continuousRetwistWordAt_eval,hp,map_one]

private theorem exists_prescribed_closed_retwist_map
    (s t : X) (M : Fin D.components → ℍ → ℍ) (hM : F.ClosedRetwistPieceMaps q s t M)
    (hCover : ∀ z : ℍ, ∃ (c : Fin D.components) (j : generated J[s]) (p : ℍ), p ∈ K[s;c] ∧ j.val • p = z) :
    ∃ f : ℍ → ℍ,
      (∀ (c : Fin D.components) (j : generated J[s]) (p : ℍ),
        p ∈ K[s;c] → f (j.val • p) = (m[s;t] j).val • M c p) ∧
      ∀ (j : generated J[s]) (z : ℍ), f (j.val • z) = (m[s;t] j).val • f z := by
  let h : generated J[s] →* PSL2 := (generated J[t]).subtype.comp (m[s;t]).toMonoidHom
  have hVert (c : Fin D.components) (k : (J[s]).group c) (z : ℍ) (hz : z ∈ K[s;c]) :
      M c (k.val • z) = h (vertexInGenerated (A := J[s]) c k) • M c z := by
    obtain ⟨a,ha,hk⟩ := Subgroup.mem_map.mp k.property
    let k' : (ρ c).val.hom.range := ⟨a,ha⟩
    have hk' : (⟨B[s;c;a],⟨a,ha,rfl⟩⟩ : (J[s]).group c) = k := Subtype.ext hk
    rw [← hk']
    change M c (B[s;c;a] • z) = (m[s;t] (vertexInGenerated (A := J[s]) c
      ⟨B[s;c;a],⟨a,ha,rfl⟩⟩)).val • M c z
    rw [F.continuousRetwistBetween_vertex q root hPaths s t c k']
    exact hM.vertex c k' z hz
  have hSeam (e : Fin r × Fin 2) (z : ℍ)
      (hz : z ∈ K[s;V[(e.1,e.2.rev)]]) (he : (J[s]).transition e • z ∈ K[s;V[e]]) :
      M (V[e]) ((J[s]).transition e • z) =
        h (seamInGenerated (A := J[s]) e) • M (V[(e.1,e.2.rev)]) z := by
    change _ = (m[s;t] (seamInGenerated (A := J[s]) e)).val • _
    rw [F.continuousRetwistBetween_seam q root hPaths s t]
    apply F.physicalRetwist_directed_closed_crossings s t Q[s] Q[t] M hM.sideZero hM.sideOne e z
    · rw [placedClosedCore,← placedInterior_closure (ρ := ρ) Q[s]]
      exact hz
    · rw [placedClosedCore,← placedInterior_closure (ρ := ρ) Q[s]]
      exact he
  exact exists_equivariant_closed_regluing (P[s]) h M
    ((F[s]).nativeClosedHalfplaneSeparation Q[s])
    (F.native_retwist_identity_paths q hPaths s) hVert hSeam hCover

/-- The literal closed pieces give one marked homeomorphism of the native
plane. The deck conjugacy is exactly evaluation of the same continuous
word at the two twists. -/
theorem exists_prescribed_retwist_marked_homeomorph (s t : X) (hRoot : q root = 1)
    (M N : Fin D.components → ℍ → ℍ)
    (hM : F.ClosedRetwistPieceMaps q s t M) (hN : F.ClosedRetwistPieceMaps q t s N)
    (hNM : ∀ c, EqOn (N c ∘ M c) id K[s;c]) (hMN : ∀ c, EqOn (M c ∘ N c) id K[t;c]) :
    ∃ H : ℍ ≃ₜ ℍ, (∀ c, EqOn H (M c) K[s;c]) ∧
      ∀ (j : generated J[s]) (z : ℍ), H (j.val • z) = (m[s;t] j).val • H z := by
  have hGerm (u : X) (z : ℍ) :
      ∃ (a b : Fin D.components) (j k : generated J[u]),
        (Homeomorph.smul j.val) '' K[u;a] ∪ (Homeomorph.smul k.val) '' K[u;b] ∈ 𝓝 z := by
    have hr : q root u = 1 := congrArg (fun a : C(Fin r → ℝ,PSL2) => a u) hRoot
    let hP := F.native_retwist_identity_paths q hPaths u
    obtain ⟨Γ,cut,hDeck,_,_,hs,hA,_,_,_,_⟩ := (F[u]).actual_cofinite_parent_marked_geometry
      Q[u] (original_childCuffAtlas (ρ := ρ)) root hr hP
    have hAxes := (F[u]).downstairsCut_eq_projectedSideAxes Q[u] Γ.val cut
      (fun e => (hA e).2.1) (fun e => (hA e).2.2)
    exact (F[u]).actual_prescribed_two_closed_piece_germs Q[u] Γ.val cut hDeck hP hAxes hs root z
  have hCover (u : X) (z : ℍ) :
      ∃ (a : Fin D.components) (j : generated J[u]) (p : ℍ), p ∈ K[u;a] ∧ j.val • p = z := by
    obtain ⟨a,b,j,k,hG⟩ := hGerm u z
    rcases mem_of_mem_nhds hG with ⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩
    · exact ⟨a,j,p,hp,rfl⟩
    · exact ⟨b,k,p,hp,rfl⟩
  obtain ⟨f,hf,he⟩ := F.exists_prescribed_closed_retwist_map q root hPaths s t M hM (hCover s)
  obtain ⟨g,hg,_⟩ := F.exists_prescribed_closed_retwist_map q root hPaths t s N hN (hCover t)
  have hg' (c : Fin D.components) (j : generated J[t]) (z : ℍ) (hz : z ∈ K[t;c]) :
      g (j.val • z) = ((m[s;t]).symm j).val • N c z := hg c j z hz
  obtain ⟨H,hH,hEquiv⟩ := exists_closed_regluing_homeomorph (P[s]) (P[t]) (m[s;t]) M N f g
    hM.continuous hN.continuous hM.mapsTo hN.mapsTo hNM hMN hf hg' (hGerm s) (hGerm t) he
  refine ⟨H,fun c z hz => (hH z).trans ?_,hEquiv⟩
  simpa only [Subgroup.coe_one,one_smul,map_one] using hf c 1 z hz

#print axioms exists_prescribed_retwist_marked_homeomorph

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
