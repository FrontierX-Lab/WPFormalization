import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistInvertPieces
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedPantsNativeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PrescribedRetwistPantsType
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphGenus
import Papers.WP.Proof.Topology.PlaneIsotopyFromLocalIdentity

/-! The original pants graph at any two twists has an actual oriented
marked developing homeomorphism. Its action on the deck group is the
fixed continuous-word isomorphism, with the exact real cuff phases. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.GenuineChildCut WP.V5.Local.CutTree WP.V5.Local.CutNielsen
open WP.V5.ActualCutFibre WP.V5.Stage1.CoherentLift GraphSeam
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut Axial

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

private def extend_closed_piece_map {C D : Set ℍ} (h : C ≃ₜ D) (z : ℍ) : ℍ := by
  classical
  exact if hz : z ∈ C then (h ⟨z,hz⟩).val else z

private theorem extend_closed_piece_map_apply {C D : Set ℍ} (h : C ≃ₜ D) {z : ℍ} (hz : z ∈ C) :
    extend_closed_piece_map h z = (h ⟨z,hz⟩).val := by simp [extend_closed_piece_map,hz]

private theorem extend_closed_piece_map_continuousOn {C D : Set ℍ} (h : C ≃ₜ D) :
    ContinuousOn (extend_closed_piece_map h) C := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : C.domRestrict (extend_closed_piece_map h) = fun z => (h z).val :=
    funext fun z => extend_closed_piece_map_apply h z.property
  rw [he]
  exact continuous_subtype_val.comp h.continuous

private theorem extend_closed_piece_map_mapsTo {C D : Set ℍ} (h : C ≃ₜ D) :
    MapsTo (extend_closed_piece_map h) C D := by
  intro z hz
  rw [extend_closed_piece_map_apply h hz]
  exact (h ⟨z,hz⟩).property

private theorem extend_closed_piece_map_inverse {C D : Set ℍ} (h : C ≃ₜ D) :
    EqOn (extend_closed_piece_map h.symm ∘ extend_closed_piece_map h) id C := by
  intro z hz
  change extend_closed_piece_map h.symm (extend_closed_piece_map h z) = z
  rw [extend_closed_piece_map_apply h hz,extend_closed_piece_map_apply h.symm (h ⟨z,hz⟩).property]
  exact congrArg Subtype.val (h.symm_apply_apply ⟨z,hz⟩)

/-- The exact original marked retwist transports all named lifted
physical wall ranges and their selected real phases. -/
theorem actual_prescribed_chamber_retwist_wall_marking
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1)
    (s t : X) :
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧
      (∀ (g : generated J[s]) (p : ℍ),
        H (g.val • p) = (F.continuousRetwistBetween q root hPaths s t g).val • H p) ∧
      ∀ (e : Fin r × Fin 2) (a : ℝ),
        H L[s;e;a] = L[t;e;(a + if e.2 = 0 then 0 else t e.1 - s e.1)] := by
  classical
  have hPs (a b : Fin D.components) : ∃ w : Word J[s] a b, w.eval = 1 := by
    obtain ⟨p,hp⟩ := hPaths a b
    refine ⟨F.continuousRetwistWordAt q s p,?_⟩
    rw [continuousRetwistWordAt_eval,hp,map_one]
  have hRs (a : X) : q root a = 1 := congrArg (fun f : C(Fin r → ℝ,PSL2) => f a) hRoot
  obtain ⟨Γ,cut,hDeck,_,_,hSimple,hA,C,_,hC,_⟩ := (F[s]).actual_cofinite_parent_marked_geometry Q[s]
    (original_childCuffAtlas (ρ := ρ)) root (hRs s) hPs
  let l := surfaceLift Γ.val
  let _ : DiscreteTopology l.group := lift_discrete (Deck Γ.val) l
  let _ : IsCancelSMul (Deck Γ.val) ℍ := native_free_of_torsionFree (Deck Γ.val) Γ.val.property.2
  let _ : IsCancelSMul l.group ℍ := lift_free (Deck Γ.val) l
  let κ := prescribedNativeTuple Γ.val l cut
  let K := orderedCut l.group κ
  obtain ⟨hi,hs,hd⟩ := prescribedNativeTuple_simple_disjoint Γ.val l cut hSimple
  have hAxis (e : Fin r) := (hA e).2.1
  choose z hz using fun c => componentRegion_nonempty Γ.val cut (C c)
  let U (c : Fin D.components) := pieceDomain l.group K (z c)
  let GroupAt (c : Fin D.components) := pieceGroup l.group K (z c)
  have hU (c : Fin D.components) : U c = K[s;c] :=
    congrArg closure ((prescribedNativeTuple_chamber_eq Γ.val l cut (C c) (hz c)).trans (hC c).1)
  have hLocal (c : Fin D.components) := (F[s]).original_prescribed_native_chamber_retwist Q[s] Γ.val l cut
    hDeck hAxis C (fun i => (hC i).1) (fun i => (hC i).2.2) hi hs hd c (z c) (hz c)
  let phase (e : Fin r × Fin 2) := if e.2 = 0 then 0 else t e.1 - s e.1
  choose V hVO hVNE hFamily using hLocal
  choose Uiso hCont hZero hFix hInv hMove using fun c => hFamily c (fun e => phase e.val)
  let W (c : Fin D.components) : ℍ ≃ₜ ℍ := Homeomorph.smul (q c t * (q c s)⁻¹)
  have hW (c : Fin D.components) : W c '' U c = K[t;c] := by
    rw [hU c]
    change W c '' closure (placedInterior (ρ := ρ) Q[s] c) = closure (placedInterior (ρ := ρ) Q[t] c)
    rw [placedInterior_closure,placedInterior_closure,image_image]
    exact image_congr fun p _ => by
      change (q c t * (q c s)⁻¹) • (q c s • p) = q c t • p
      rw [mul_smul,inv_smul_smul]
  let E (c : Fin D.components) : U c ≃ₜ K[t;c] := (W c).subtype (fun p => by
    rw [← hW c]
    exact ((W c).injective.mem_set_image).symm)
  let H (c : Fin D.components) : K[s;c] ≃ₜ K[t;c] :=
    (Homeomorph.setCongr (hU c).symm).trans ((Uiso c 1).trans (E c))
  let M (c : Fin D.components) := extend_closed_piece_map (H c)
  let N (c : Fin D.components) := extend_closed_piece_map (H c).symm
  have hMValue (c : Fin D.components) (p : ℍ) (hp : p ∈ U c) :
      M c p = W c ((Uiso c 1 ⟨p,hp⟩).val) :=
    extend_closed_piece_map_apply (H c) (hU c ▸ hp)
  have hVertex (c : Fin D.components) (a : (ρ c).val.hom.range) (p : ℍ) (hp : p ∈ K[s;c]) :
      M c (B[s;c;a.val] • p) = B[t;c;a.val] • M c p := by
    let g := B[s;c;a.val]
    have hg : g ∈ (J[s]).group c := ⟨a.val,a.property,rfl⟩
    have hgNative : g ∈ Deck (cutSurface Γ.val l K (z c)) := by
      rw [prescribedNativeTuple_cutSurface_group Γ.val l cut (C c) (hz c),(hC c).2.2]
      exact hg
    obtain ⟨g',hg',he⟩ := Subgroup.mem_map.mp hgNative
    let d := l.equivalence.symm g'
    have hD : d ∈ pieceStabilizer l.group K (z c) :=
      (cutStabilizer_mem Γ.val l K (z c) d).mp ((l.equivalence.apply_symm_apply g').symm ▸ hg')
    let d' : GroupAt c := ⟨d,Subgroup.mem_map.mpr ⟨d,hD,rfl⟩⟩
    have hAct (p : ℍ) : (d' : SL(2,ℝ)) • p = g • p := by
      have h := lift_action (Deck Γ.val) l d p
      change (g' : PSL2) = g at he
      rw [show l.equivalence d = g' from l.equivalence.apply_symm_apply g',he] at h
      exact h.symm
    let hp₀ : p ∈ U c := (hU c).symm ▸ hp
    have hInvD := hInv c 1 d' ⟨p,hp₀⟩
    have hp₁ : g • p ∈ U c := (hAct p) ▸ pieceDomain_invariant l.group K (z c) d' p hp₀
    rw [hMValue c _ hp₁,hMValue c _ hp₀]
    have he' : (Uiso c 1 ⟨g • p,hp₁⟩).val =
        g • (Uiso c 1 ⟨p,hp₀⟩).val := by
      let pD : U c := ⟨(d' : SL(2,ℝ)) • p,pieceDomain_invariant l.group K (z c) d' p hp₀⟩
      have hpD : pD = ⟨g • p,hp₁⟩ := Subtype.ext (hAct p)
      calc
        _ = (Uiso c 1 pD).val := congrArg (fun x => (Uiso c 1 x).val) hpD.symm
        _ = (d' : SL(2,ℝ)) • (Uiso c 1 ⟨p,hp₀⟩).val := congrArg Subtype.val hInvD
        _ = _ := hAct _
    rw [he']
    let y : ℍ := (Uiso c 1 ⟨p,hp₀⟩).val
    change (q c t * (q c s)⁻¹) • (g • y) = B[t;c;a.val] • ((q c t * (q c s)⁻¹) • y)
    have heG : (q c t * (q c s)⁻¹) * g = B[t;c;a.val] * (q c t * (q c s)⁻¹) := by
      dsimp only [g]
      group
    rw [← mul_smul,← mul_smul,heG]
  have hSides (e : Fin r × Fin 2) (a : ℝ) :
      M (V[e]) L[s;e;a] = L[t;e;(a + phase e)] := by
    have hAxisMem : L[s;e;a] ∈ (F[s]).placedAxis Q[s] e := ⟨_,mem_range_self a,rfl⟩
    have hp : L[s;e;a] ∈ U (V[e]) := by
      rw [hU,show K[s;V[e]] = closure (placedInterior (ρ := ρ) Q[s] (V[e])) from rfl,
        placedInterior_closure]
      exact (F[s]).placedAxis_subset_closedCore Q[s] e hAxisMem
    rw [hMValue _ _ hp,hMove (V[e]) 1 ⟨e,rfl⟩ a ⟨_,hp⟩ rfl]
    change (q (V[e]) t * (q (V[e]) s)⁻¹) •
      (q (V[e]) s • conjugateAxis (F.frame e.1 e.2) (a + (1:ℝ) * phase e)) = _
    rw [mul_smul,inv_smul_smul,one_mul]
  have hM : F.ClosedRetwistPieceMaps q s t M := ⟨
    fun c => extend_closed_piece_map_continuousOn (H c),
    fun c => extend_closed_piece_map_mapsTo (H c),hVertex,
    fun e a => by simpa [phase] using hSides (e,0) a,
    fun e a => by simpa [phase,add_sub_assoc] using hSides (e,1) a⟩
  have hNM (c : Fin D.components) := extend_closed_piece_map_inverse (H c)
  have hMN (c : Fin D.components) : EqOn (M c ∘ N c) id K[t;c] := by
    simpa only [Homeomorph.symm_symm] using extend_closed_piece_map_inverse (H c).symm
  have hN := F.closed_retwist_piece_maps_inverse q s t M N hM
    (fun c => extend_closed_piece_map_continuousOn (H c).symm)
    (fun c => extend_closed_piece_map_mapsTo (H c).symm) hNM hMN
  obtain ⟨T,hT,hEquiv⟩ := F.exists_prescribed_retwist_marked_homeomorph q root hPaths s t hRoot M N hM hN hNM hMN
  refine ⟨T,?_,hEquiv,?_⟩
  swap
  · intro e a
    have hMem : L[s;e;a] ∈ (F[s]).placedAxis Q[s] e := ⟨_,mem_range_self a,rfl⟩
    have hC : L[s;e;a] ∈ K[s;V[e]] := by
      change L[s;e;a] ∈ closure (placedInterior (ρ := ρ) Q[s] (V[e]))
      rw [placedInterior_closure]
      exact (F[s]).placedAxis_subset_closedCore Q[s] e hMem
    exact (hT (V[e]) hC).trans (hSides e a)
  obtain ⟨p,hp⟩ := hVNE root
  obtain ⟨O,hO,hVO'⟩ := isOpen_induced_iff.mp (hVO root)
  have hpO : p.val ∈ O := (show (p : U root) ∈ Subtype.val ⁻¹' O from hVO'.symm ▸ hp)
  have hpCl : p.val ∈ closure ((P[s]).interior root) := hU root ▸ p.property
  obtain ⟨a,haO,haI⟩ := mem_closure_iff_nhds.mp hpCl O (hO.mem_nhds hpO)
  have hInt : IsOpen ((P[s]).interior root) := by
    change IsOpen (placedInterior (ρ := ρ) Q[s] root)
    rw [← (hC root).1]
    exact componentRegion_isOpen Γ.val cut (C root)
  apply WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq T a
  filter_upwards [(hO.inter hInt).mem_nhds ⟨haO,haI⟩] with y hy
  have hyK : y ∈ K[s;root] := subset_closure hy.2
  have hyU : y ∈ U root := (hU root).symm ▸ hyK
  have hyV : (⟨y,hyU⟩ : U root) ∈ V root :=
    hVO' ▸ (show (⟨y,hyU⟩ : U root) ∈ Subtype.val ⁻¹' O from hy.1)
  rw [hT root hyK,hMValue root y hyU,hFix root 1 _ hyV]
  change (q root t * (q root s)⁻¹) • y = y
  simp only [hRs,inv_one,mul_one,one_smul]

/-- On an actual original graph of bordered chambers, the common continuous marking is
represented by a genuine orientation-preserving homeomorphism of the
developing plane, at every pair of full real twist coordinates. -/
theorem actual_prescribed_chamber_retwist_marking
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1)
    (s t : X) :
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧
      ∀ (g : generated J[s]) (p : ℍ),
        H (g.val • p) = (F.continuousRetwistBetween q root hPaths s t g).val • H p := by
  obtain ⟨H,hH,hEquiv,_⟩ := F.actual_prescribed_chamber_retwist_wall_marking q root hPaths hRoot s t
  exact ⟨H,hH,hEquiv⟩

/-- On an actual original pants graph, the common continuous marking is
represented by a genuine orientation-preserving homeomorphism of the
developing plane, at every pair of full real twist coordinates. -/
theorem actual_prescribed_pants_retwist_marking
    (root : Fin D.components)
    (hPaths : ∀ a b, ∃ w : Word (F.continuousRetwistAlgebra q) a b, w.eval = 1)
    (hRoot : q root = 1)
    (_hGenus : ∀ c, D.genus c = 0) (_hEnds : ∀ c, D.boundaryCount c = 3)
    (s t : X) :
    ∃ H : ℍ ≃ₜ ℍ, IsotopicToIdentity H ∧
      ∀ (g : generated J[s]) (p : ℍ),
        H (g.val • p) = (F.continuousRetwistBetween q root hPaths s t g).val • H p :=
  F.actual_prescribed_chamber_retwist_marking q root hPaths hRoot s t

#print axioms actual_prescribed_chamber_retwist_wall_marking
#print axioms actual_prescribed_chamber_retwist_marking
#print axioms actual_prescribed_pants_retwist_marking

end WP.V5.Stage1.DisjointCarriers.PrescribedGraphFrames
