import Papers.WP.Proof.Geometry.SourceBorderedClassics.EquivariantConvexSegment
import Papers.WP.Proof.Geometry.ActualFiniteCutCuspSeparation
import Papers.WP.Proof.Geometry.HyperbolicSimpleGeodesic
import Papers.WP.Proof.Topology.Annulus.ClosedLoopClasses
import Papers.WP.Proof.Geometry.ActualFiniteCutInteriorPrimitives

/-! A class forced by topology to meet a compact seam in the actual
convex open quotient has a hyperbolic deck endpoint. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 380000

open Set Function Metric _root_.Topology
open scoped UpperHalfPlane MatrixGroups Topology unitInterval

namespace WP.V5.BoundaryRelabelProposal

open WP.External.ShortLoopStraighteningGeometry WP.External.HyperbolicPacking
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FreeLoops ConvexDomain FiniteCut
open WP.V5.Stage1.BorderedClassics
open WP.Topology.SimpleLoopPrimitive (mapLoop)

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
variable (U : Set ℍ) (hInv : Invariant Γ U) (hConv : GeodesicallyConvex U)
local notation "Q" => imageDomain Γ U
local notation "π" => OrbitSurface.projection Γ

def convexSeamOrbitInclusion : C(Q,OrbitSurface Γ) := ⟨Subtype.val,continuous_subtype_val⟩

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
include hConv in
private theorem aligned_convex_loops_freelyHomotopic (f g : ClosedLoop Q)
    (F G : C(I,ℍ)) (hFU : ∀ t, F t ∈ U) (hGU : ∀ t, G t ∈ U)
    (hF : ∀ t, π (F t) = (f.map t).val)
    (hG : ∀ t, π (G t) = (g.map t).val)
    (γ : Γ) (hf : F 1 = (γ : SL(2, ℝ)) • F 0)
    (hg : G 1 = (γ : SL(2, ℝ)) • G 0) : f.FreelyHomotopic g := by
  let H (a : I × I) : U := ⟨physicalSegment (F a.2) (G a.2) a.1,
    physicalSegment_mem U hConv (hFU a.2) (hGU a.2) a.1⟩
  have hH : Continuous H :=
    (continuous_physicalSegment.comp ((F.continuous.comp continuous_snd).prodMk
      (G.continuous.comp continuous_snd) |>.prodMk continuous_fst)).subtype_mk _
  refine ⟨{
    toFun := restrictedProjection Γ U ∘ H
    continuous_toFun := (continuous_restrictedProjection Γ U).comp hH
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply Subtype.ext
    change π (physicalSegment (F t) (G t) 0) = (f.map t).val
    rw [physicalSegment_zero,hF]
  · intro t
    apply Subtype.ext
    change π (physicalSegment (F t) (G t) 1) = (g.map t).val
    rw [physicalSegment_one,hG]
  · intro t
    apply Subtype.ext
    change π (physicalSegment (F 0) (G 0) t) = π (physicalSegment (F 1) (G 1) t)
    rw [hf,hg,physicalSegment_smul]
    exact (OrbitSurface.projection_smul Γ γ _).symm

include hInv in
private theorem lift_convex_loop (f : ClosedLoop Q) :
    ∃ (F : C(I,ℍ)) (γ : Γ), (∀ t, F t ∈ U) ∧
      (∀ t, π (F t) = (f.map t).val) ∧ F 1 = (γ : SL(2, ℝ)) • F 0 := by
  obtain ⟨F,γ,hF,hγ⟩ := exists_deck_lift Γ (mapLoop (convexSeamOrbitInclusion Γ U) f)
  have hValue (t : I) : π (F t) = (f.map t).val := congrFun hF t
  refine ⟨F,γ,fun t => ?_,hValue,hγ⟩
  have hP : π (F t) ∈ Q := (hValue t).symm ▸ (f.map t).property
  obtain ⟨z,hz,he⟩ := hP
  obtain ⟨η,hη⟩ := (OrbitSurface.projection_eq_iff Γ z (F t)).mp he
  exact hη ▸ hInv η z hz

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem continuous_orbitSegment (γ : Γ) :
    Continuous (fun p : ℍ × I => physicalSegment p.1 ((γ : SL(2, ℝ)) • p.1) p.2) := by
  have hF : Continuous (fun p : ℍ × I => p.1) := continuous_fst
  have hG : Continuous (fun p : ℍ × I => (γ : SL(2, ℝ)) • p.1) :=
    (continuous_const_smul (γ : SL(2, ℝ))).comp hF
  let args (p : ℍ × I) : (ℍ × ℍ) × I := ((p.1,(γ : SL(2, ℝ)) • p.1),p.2)
  have hArgs : Continuous args := (hF.prodMk hG).prodMk continuous_snd
  change Continuous ((fun p : (ℍ × ℍ) × I => physicalSegment p.1.1 p.1.2 p.2) ∘ args)
  exact continuous_physicalSegment.comp hArgs

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem continuous_fixed_orbitSegment (γ : Γ) (x : ℍ) :
    Continuous (fun t : I => physicalSegment x ((γ : SL(2, ℝ)) • x) t) := by
  let y := (γ : SL(2, ℝ)) • x
  let K : NNReal := ⟨dist x y,dist_nonneg⟩
  have h : LipschitzWith K (physicalSegment x y) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [physicalSegment_dist]
    change dist (s : ℝ) (t : ℝ) * dist x y ≤ dist x y * dist (s : ℝ) (t : ℝ)
    rw [mul_comm]
  exact h.continuous

include hInv hConv in
private def convexDeckSegmentLoop (γ : Γ) (x : U) : ClosedLoop Q := by
  let G (t : I) : U := ⟨physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) t,
    physicalSegment_mem U hConv x.property (hInv γ x.val x.property) t⟩
  have hG : Continuous G := (continuous_fixed_orbitSegment Γ γ x.val).subtype_mk _
  refine ⟨(⟨restrictedProjection Γ U,continuous_restrictedProjection Γ U⟩ : C(U,Q)).comp ⟨G,hG⟩,
    Subtype.ext ?_⟩
  change π (physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) 0) =
    π (physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) 1)
  rw [physicalSegment_zero,physicalSegment_one]
  exact (OrbitSurface.projection_smul Γ γ _).symm

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
include hInv hConv in
private theorem freelyHomotopic_convexDeckSegmentLoop (f : ClosedLoop Q)
    (F : C(I,ℍ)) (hFU : ∀ t, F t ∈ U)
    (hF : ∀ t, π (F t) = (f.map t).val)
    (γ : Γ) (hEnd : F 1 = (γ : SL(2, ℝ)) • F 0) (x : U) :
    f.FreelyHomotopic (convexDeckSegmentLoop Γ U hInv hConv γ x) := by
  let G : C(I,ℍ) := ⟨fun t => physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) t,
    continuous_fixed_orbitSegment Γ γ x.val⟩
  apply aligned_convex_loops_freelyHomotopic Γ U hConv f _ F G hFU
    (fun t => physicalSegment_mem U hConv x.property (hInv γ x.val x.property) t) hF
    (fun _ => rfl) γ hEnd
  change physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) 1 =
    (γ : SL(2, ℝ)) • physicalSegment x.val ((γ : SL(2, ℝ)) • x.val) 0
  rw [physicalSegment_zero,physicalSegment_one]

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem displacement_segment_le (γ : Γ) (x : ℍ) (t : I) :
    dist (physicalSegment x ((γ : SL(2, ℝ)) • x) t)
      ((γ : SL(2, ℝ)) • physicalSegment x ((γ : SL(2, ℝ)) • x) t) ≤
      3 * dist x ((γ : SL(2, ℝ)) • x) := by
  let y := (γ : SL(2, ℝ)) • x
  let q := physicalSegment x y t
  have hq : dist q x ≤ dist x y := calc
    dist q x = dist (physicalSegment x y t) (physicalSegment x y 0) := by rw [physicalSegment_zero]
    _ = dist (t : ℝ) 0 * dist x y := physicalSegment_dist x y t 0
    _ ≤ dist x y := by
      have ht : dist (t : ℝ) 0 ≤ 1 := by
        rw [Real.dist_eq,sub_zero,abs_of_nonneg t.property.1]
        exact t.property.2
      exact mul_le_of_le_one_left dist_nonneg ht
  calc
    dist q ((γ : SL(2, ℝ)) • q) ≤ dist q x + dist x y + dist y ((γ : SL(2, ℝ)) • q) :=
      dist_triangle4 _ _ _ _
    _ ≤ 3 * dist x y := by
      have he : dist y ((γ : SL(2, ℝ)) • q) = dist x q := (isometry_smul ℍ (γ : SL(2, ℝ))).dist_eq _ _
      rw [he,dist_comm x q]
      linarith only [hq]

include hInv hConv in
/-- Topologically unavoidable compact crossing gives an original
hyperbolic deck word in the native open convex quotient. -/
theorem convex_cut_loop_deck_hyperbolic_of_forced_compact_crossing (f : ClosedLoop Q)
    (K : Set Q) (hK : IsCompact K) (hProper : ∃ p : Q, p ∉ K)
    (hMeet : ∀ g, f.FreelyHomotopic g → (g.trace ∩ K).Nonempty) :
    ∃ (F : C(I,ℍ)) (γ : Γ), (∀ t, F t ∈ U) ∧
      (∀ t, π (F t) = (f.map t).val) ∧ F 1 = (γ : SL(2, ℝ)) • F 0 ∧
      2 < |Matrix.trace (γ : SL(2, ℝ)).val| := by
  obtain ⟨F,γ,hFU,hF,hEnd⟩ := lift_convex_loop Γ U hInv f
  have hγ : γ ≠ 1 := by
    intro he
    obtain ⟨p,hp⟩ := hProper
    obtain ⟨x,hx,hpx⟩ := p.property
    let g : ClosedLoop Q := ⟨ContinuousMap.const _ p,rfl⟩
    let G : C(I,ℍ) := ContinuousMap.const _ x
    have hHom : f.FreelyHomotopic g :=
      aligned_convex_loops_freelyHomotopic Γ U hConv f g F G hFU (fun _ => hx) hF
        (fun _ => hpx) γ hEnd (by simp [G,he])
    obtain ⟨q,hq,hqK⟩ := hMeet g hHom
    obtain ⟨t,rfl⟩ := hq
    exact hp hqK
  refine ⟨F,γ,hFU,hF,hEnd,?_⟩
  by_contra! h
  have ht : |Matrix.trace (γ : SL(2, ℝ)).val| = 2 := le_antisymm h (abs_trace_ge_two Γ γ)
  let L : Set (OrbitSurface Γ) := Subtype.val '' K
  let A : Set ℍ := π ⁻¹' L
  have hA : Invariant Γ A := by
    intro η x hx
    change π (η • x) ∈ L
    rwa [OrbitSurface.projection_smul]
  have hImage : imageDomain Γ A = L := (OrbitSurface.projection_surjective Γ).image_preimage _
  have hL : IsCompact (imageDomain Γ A) := hImage.symm ▸ hK.image continuous_subtype_val
  obtain ⟨ε,hε,hGap⟩ := exists_uniform_domain_displacement_gap Γ A (F 0) hA hL
  obtain ⟨x,hx,hSmall⟩ := exists_small_parabolic_displacement_in_convex Γ U hInv hConv
    (F 0) (hFU 0) γ hγ ht (ε/3) (by positivity)
  let g := convexDeckSegmentLoop Γ U hInv hConv γ ⟨x,hx⟩
  obtain ⟨p,hpt,hpK⟩ := hMeet g (freelyHomotopic_convexDeckSegmentLoop Γ U hInv hConv
    f F hFU hF γ hEnd ⟨x,hx⟩)
  obtain ⟨t,rfl⟩ := hpt
  have hAt : physicalSegment x ((γ : SL(2, ℝ)) • x) t ∈ A :=
    ⟨g.map t,hpK,rfl⟩
  have hLow : ε ≤ dist (physicalSegment x ((γ : SL(2, ℝ)) • x) t)
      ((γ : SL(2, ℝ)) • physicalSegment x ((γ : SL(2, ℝ)) • x) t) := by
    simpa only [Subgroup.smul_def] using hGap _ hAt γ hγ
  have hUpper := displacement_segment_le Γ γ x t
  linarith only [hLow,hUpper,hSmall]

#print axioms convex_cut_loop_deck_hyperbolic_of_forced_compact_crossing

omit [DiscreteTopology Γ] in
private theorem primitive_axis_orbitSegment (γ : Γ)
    (hγ : 2 < |Matrix.trace (γ : SL(2, ℝ)).val|)
    (hp : ∀ η : Γ, ∀ n : ℕ, 2 ≤ n → η ^ n ≠ γ)
    (t : I) :
    let a := primitiveAxis Γ γ hγ hp
    physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t =
      a.axis ((t : ℝ) * a.period) := by
  let a := primitiveAxis Γ γ hγ hp
  change physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t = a.axis ((t : ℝ) * a.period)
  have hA : (γ : SL(2, ℝ)) • a.axis 0 = a.axis a.period := by
    have h := primitiveLift_endpoints Γ a
    have hD : a.deck = deckEquiv Γ γ := rfl
    rw [hD,MulEquiv.symm_apply_apply] at h
    change a.axis (1 * a.period) = (γ : SL(2, ℝ)) • a.axis (0 * a.period) at h
    simpa only [one_mul,zero_mul] using h.symm
  rw [hA]
  symm
  apply physicalSegment_eq_of_dist
  · rw [a.isometry.dist_eq,a.isometry.dist_eq,Real.dist_eq,Real.dist_eq,zero_sub,zero_sub,abs_neg,abs_neg,
      abs_of_nonneg (mul_nonneg t.property.1 a.period_pos.le),abs_of_nonneg a.period_pos.le]
  · rw [a.isometry.dist_eq,a.isometry.dist_eq,Real.dist_eq,Real.dist_eq,zero_sub,abs_neg,
      abs_of_nonneg a.period_pos.le,abs_of_nonpos
        (sub_nonpos.mpr (mul_le_of_le_one_left a.period_pos.le t.property.2))]
    ring

include hInv hConv in
/-- The forced crossing also rules out an axial boundary representative.
A segment on the convex boundary can be approximated by segments inside
the actual open domain, through loops missing the same compact seam. -/
theorem convex_cut_loop_primitive_axis_inside_of_forced_compact_crossing
    (C : Set ℍ) (hCl : C = closure U) (hInt : interior C = U)
    (hInvC : Invariant Γ C) (hConvC : GeodesicallyConvex C)
    (f : ClosedLoop Q) (hSimple : f.Simple)
    (K : Set Q) (hK : IsCompact K) (hProper : ∃ p : Q, p ∉ K)
    (hMeet : ∀ g, f.FreelyHomotopic g → (g.trace ∩ K).Nonempty) :
    ∃ a : PrimitiveAxis (DeckGroup Γ) univ, range a.axis ⊆ U ∧
      ∃ g : ClosedLoop Q, f.FreelyHomotopic g ∧ g.Simple ∧
        mapLoop (convexSeamOrbitInclusion Γ U) g = primitiveLoop Γ a := by
  obtain ⟨F,γ,hFU,hF,hEnd,hγ⟩ := convex_cut_loop_deck_hyperbolic_of_forced_compact_crossing
    Γ U hInv hConv f K hK hProper hMeet
  let f₀ := mapLoop (convexSeamOrbitInclusion Γ U) f
  have hSimple₀ : f₀.Simple := fun _ hs _ ht he => hSimple hs ht (Subtype.ext he)
  have hp := primitive_of_simple_hyperbolic_lift Γ f₀ hSimple₀ F hF γ hEnd hγ
  let a := primitiveAxis Γ γ hγ hp
  have hClosed : IsClosed C := hCl.symm ▸ isClosed_closure
  have hAxis := primitiveAxis_range_subset Γ C hInvC hClosed hConvC
    ⟨F 0,hCl.symm ▸ subset_closure (hFU 0)⟩ a
  have ha : range a.axis ⊆ U := by
    rcases isometric_axis_interior_or_frontier C hClosed hConvC a.axis a.isometry hAxis with h | h
    · exact hInt ▸ h
    · exfalso
      let L : Set (OrbitSurface Γ) := Subtype.val '' K
      let D (p : ℍ × I) : OrbitSurface Γ :=
        π (physicalSegment p.1 ((γ : SL(2, ℝ)) • p.1) p.2)
      have hD : Continuous D := (OrbitSurface.continuous_projection Γ).comp (continuous_orbitSegment Γ γ)
      let O : Set (ℍ × I) := D ⁻¹' Lᶜ
      have hO : IsOpen O := hD.isOpen_preimage _ ((hK.image continuous_subtype_val).isClosed.isOpen_compl)
      have hAvoid : ({a.axis 0} : Set ℍ) ×ˢ (univ : Set I) ⊆ O := by
        rintro ⟨x,t⟩ ⟨hx,_⟩
        have he : x = a.axis 0 := hx
        subst x
        intro hin
        have hQuot : π (physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t) ∈ Q := by
          obtain ⟨p,_,he⟩ := hin
          change p.val = π (physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t) at he
          exact he ▸ p.property
        have hSeg : physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t ∈ U := by
          rw [← preimage_imageDomain Γ U hInv]
          exact hQuot
        rw [primitive_axis_orbitSegment Γ γ hγ hp t,← hInt] at hSeg
        exact (h (mem_range_self ((t : ℝ) * a.period))).2 hSeg
      obtain ⟨V,J,hV,_,hMem,hJ,hProd⟩ := generalized_tube_lemma
        (isCompact_singleton (x := a.axis 0)) (isCompact_univ (X := I)) hO hAvoid
      have hClA : a.axis 0 ∈ closure U := hCl ▸ hAxis (mem_range_self 0)
      obtain ⟨x,hxV,hxU⟩ := (_root_.mem_closure_iff.mp hClA) V hV (hMem rfl)
      let g := convexDeckSegmentLoop Γ U hInv hConv γ ⟨x,hxU⟩
      obtain ⟨p,hp,hpK⟩ := hMeet g
        (freelyHomotopic_convexDeckSegmentLoop Γ U hInv hConv f F hFU hF γ hEnd ⟨x,hxU⟩)
      obtain ⟨t,rfl⟩ := hp
      exact (hProd ⟨hxV,hJ (mem_univ t)⟩ : (x,t) ∈ O) ⟨g.map t,hpK,rfl⟩
  let x : U := ⟨a.axis 0,ha (mem_range_self 0)⟩
  let g := convexDeckSegmentLoop Γ U hInv hConv γ x
  have hEq (t : I) : (g.map t).val = (primitiveLoop Γ a).map t := by
    change π (physicalSegment (a.axis 0) ((γ : SL(2, ℝ)) • a.axis 0) t) =
      π (a.axis ((t : ℝ) * a.period))
    rw [primitive_axis_orbitSegment Γ γ hγ hp t]
  have hSimpleA : (primitiveLoop Γ a).Simple :=
    primitiveLoop_simple_of_simple_lift Γ f₀ hSimple₀ F hF γ hEnd hγ hp
  refine ⟨a,ha,g,freelyHomotopic_convexDeckSegmentLoop Γ U hInv hConv f F hFU hF γ hEnd x,
    ?_,WP.Topology.SimpleLoopPrimitive.mapLoop_eq_of_pointwise g (convexSeamOrbitInclusion Γ U) _ hEq⟩
  intro t ht s hs he
  apply hSimpleA ht hs
  rw [← hEq t,← hEq s,he]

#print axioms convex_cut_loop_primitive_axis_inside_of_forced_compact_crossing

end WP.V5.BoundaryRelabelProposal
