import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCNoFixedCuffChamber
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSingletonTreeRetwist
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCoincidentPhysicalSlide
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedWallPermutation
import Papers.WP.Proof.Local.ParabolicCut.Nonaxial
import Papers.WP.Proof.Geometry.NativeQuotientGeometry.Complete
import Papers.WP.Proof.Local.WeilPetersson.FNCoordinates
import Papers.WP.Proof.Local.BorderedWP.Coordinates

/-! Exact length preservation and simultaneous physical twists on the
two original marked spaces near a terminal pair of pants. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.BorderedSource
open WP.V5.BoundaryRelabelProposal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

variable (Γ : SurfaceGroup) {n : ℕ} (a : Fin n → PSLAxis Γ)

private theorem terminal_wall_or_chamber (z : ℍ) :
    (∃ c, z ∈ componentRegion Γ a c) ∨ ∃ L : LiftedWall Γ a, z ∈ L.val := by
  by_cases hz : z ∈ cutOpen Γ a
  · exact Or.inl ⟨ConnectedComponents.mk (⟨z,hz⟩ : CutPoint Γ a),hz,rfl⟩
  rw [mem_cutOpen_iff_wallValue] at hz
  obtain ⟨L,hL⟩ := not_forall.mp hz
  exact Or.inr ⟨L,(wallValue_eq_zero_iff Γ a L z).mp (not_not.mp hL)⟩

private def terminal_open_region (P : Vertex Γ a → Prop) : Set ℍ :=
  interior {z | ∀ c, z ∈ componentRegion Γ a c → P c}

private theorem terminal_mem_open_region {P : Vertex Γ a → Prop} {c : Vertex Γ a}
    {z : ℍ} (hz : z ∈ componentRegion Γ a c) (hc : P c) :
    z ∈ terminal_open_region Γ a P := by
  apply interior_maximal _ (componentRegion_isOpen Γ a c) hz
  intro u hu d hd
  exact (show c = d from hu.2.symm.trans hd.2) ▸ hc

private theorem terminal_open_cover (ha : IsSimpleCut Γ a) (A : Set ℍ)
    (P : Vertex Γ a → Prop)
    (he : ∀ L : LiftedWall Γ a, (A ∩ L.val).Nonempty →
      ∀ c d, c ≠ d → L.val ⊆ frontier (componentRegion Γ a c) →
        L.val ⊆ frontier (componentRegion Γ a d) → (P c ↔ P d)) :
    A ⊆ terminal_open_region Γ a P ∪ terminal_open_region Γ a (fun v => ¬P v) := by
  intro z hz
  rcases terminal_wall_or_chamber Γ a z with ⟨c,hc⟩ | ⟨L,hL⟩
  · by_cases h : P c
    · exact Or.inl (terminal_mem_open_region Γ a hc h)
    · exact Or.inr (terminal_mem_open_region Γ a hc h)
  obtain ⟨c,d,hne,_,_,hC,hD,hg⟩ := wall_two_chambers Γ a ha L
  obtain ⟨U,hU,hzU,hU'⟩ := hg z hL
  have hh (Q : Vertex Γ a → Prop) (hc : Q c) (hd : Q d) : z ∈ terminal_open_region Γ a Q := by
    apply interior_maximal _ hU hzU
    intro w hw v hv
    rcases hU' hw with (hw | hw) | hw
    · exact ((mem_cutOpen_iff_wallValue Γ a w).mp hv.1 L
        ((wallValue_eq_zero_iff Γ a L w).mpr hw)).elim
    · exact (show c = v from hw.2.symm.trans hv.2) ▸ hc
    · exact (show d = v from hw.2.symm.trans hv.2) ▸ hd
  have h := he L ⟨z,hz,hL⟩ c d hne hC hD
  by_cases hc : P c
  · exact Or.inl (hh _ hc (h.mp hc))
  · exact Or.inr (hh _ hc (h.not.mp hc))

/-- A vertex condition constant across every lifted wall meeting a
connected region holds throughout that region once verified in one chamber. -/
theorem opening_propagate_across_region (ha : IsSimpleCut Γ a) {A : Set ℍ}
    (hA : IsPreconnected A) (P : Vertex Γ a → Prop)
    (he : ∀ L : LiftedWall Γ a, (A ∩ L.val).Nonempty →
      ∀ c d, c ≠ d → L.val ⊆ frontier (componentRegion Γ a c) →
        L.val ⊆ frontier (componentRegion Γ a d) → (P c ↔ P d))
    {u v : Vertex Γ a} (hu : (A ∩ componentRegion Γ a u).Nonempty)
    (hv : (A ∩ componentRegion Γ a v).Nonempty) (hp : P u) : P v := by
  by_contra hn
  obtain ⟨p,hpA,hp'⟩ := hu
  obtain ⟨q,hqA,hq'⟩ := hv
  let S := terminal_open_region Γ a P
  let T := terminal_open_region Γ a (fun v => ¬P v)
  obtain ⟨x,_,hxS,hxT⟩ := hA S T isOpen_interior isOpen_interior
    (terminal_open_cover Γ a ha A P he)
    ⟨p,hpA,terminal_mem_open_region Γ a hp' hp⟩
    ⟨q,hqA,terminal_mem_open_region Γ a hq' hn⟩
  have hx : ∃ c, x ∈ closure (componentRegion Γ a c) := by
    rcases terminal_wall_or_chamber Γ a x with ⟨c,hc⟩ | ⟨L,hL⟩
    · exact ⟨c,subset_closure hc⟩
    obtain ⟨c,_,_,_,_,hc,_⟩ := wall_two_chambers Γ a ha L
    exact ⟨c,frontier_subset_closure (hc hL)⟩
  obtain ⟨c,hc⟩ := hx
  obtain ⟨w,⟨hwS,hwT⟩,hw⟩ := mem_closure_iff_nhds.mp hc (S ∩ T)
    ((isOpen_interior.inter isOpen_interior).mem_nhds ⟨hxS,hxT⟩)
  have hc' : P c := (interior_subset hwS) c hw
  exact (interior_subset hwT) c hw hc'

open WP.V5.Local.FN hiding componentRegion componentStabilizer wallStabilizer
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.V5.RootedHolonomy.PositiveFrame (project)

section Physical
variable {R : CofiniteSurfaceGroup} (b : PSLAxis R.val) (D : CutSides b)
  (hSimple : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
  (ρ σ : FN.Representation R) (P Q : SL(2, ℝ))
  (hP : NormalizesImageAxis ρ b.deck P) (hQ : NormalizesImageAxis σ b.deck Q) (t : ℝ)

local notation "B" => (fun _ : Fin 1 => b)
local notation "U" => (actualSingleCutComponentEquiv R.val b D.left)
local notation "W" => (actualSingleCutComponentEquiv R.val b D.right)
local notation "V" => Vertex R.val B
local notation "T" => dualGraph R.val B
local notation "F" => original_singleton_physical_weight b D ρ P t
local notation "G" => original_singleton_physical_weight b D σ Q t

include hP hQ in
private theorem terminal_physical_translation (d : Deck R.val)
    (h : ρ.hom (d * b.deck * d⁻¹) = σ.hom (d * b.deck * d⁻¹)) :
    ρ.hom d * physicalAxisTranslation P t * (ρ.hom d)⁻¹ =
      σ.hom d * physicalAxisTranslation Q t * (σ.hom d)⁻¹ := by
  obtain ⟨X,hX⟩ := QuotientGroup.mk_surjective (ρ.hom d)
  obtain ⟨Y,hY⟩ := QuotientGroup.mk_surjective (σ.hom d)
  change project X = _ at hX
  change project Y = _ at hY
  simp only [map_mul,map_inv] at h
  have he := congrArg physicalLength h
  rw [physicalLength_conjugate,physicalLength_conjugate] at he
  have h₀ : physicalAxisTranslation (X*P) (physicalLength (ρ.hom b.deck)) =
      physicalAxisTranslation (Y*Q) (physicalLength (ρ.hom b.deck)) := by
    rw [physical_slide_conjugate_frame,physical_slide_conjugate_frame,hX,hY,←hP.2,he,←hQ.2]
    exact h
  have h₁ := actual_twist_translation_eq_of_normalizations _ _ _ hP.1 h₀ t
  rwa [physical_slide_conjugate_frame,physical_slide_conjugate_frame,hX,hY] at h₁

include hSimple hP hQ in
private theorem terminal_weight_at_wall (L : LiftedWall R.val B)
    (hL : ∀ d ∈ wallStabilizer R.val B L, ρ.hom d = σ.hom d)
    (u v : V) (hne : u ≠ v) (hu : L.val ⊆ frontier (componentRegion R.val B u))
    (hv : L.val ⊆ frontier (componentRegion R.val B v)) : F u v = G u v := by
  have hs : IsSimpleCut R.val B :=
    ⟨fun _ => hSimple,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  obtain ⟨_,_,_,hOrbits,_,_,hEdge⟩ := actual_single_cuff_tree_readout R.val b D hSimple
  obtain ⟨_,hr,hRe,hR⟩ := original_singleton_physical_weight_properties b D hSimple ρ P hP t
  obtain ⟨_,hs',hSe,hS⟩ := original_singleton_physical_weight_properties b D hSimple σ Q hQ t
  have hB : b.deck ∈ edgeStabilizer R.val B U W := by
    rw [hEdge,D.edgeCyclic]
    exact Subgroup.mem_zpowers _
  have hf (x y : V) (hxy : x ≠ y) (hx : L.val ⊆ frontier (componentRegion R.val B x))
      (hy : L.val ⊆ frontier (componentRegion R.val B y))
      (h : orbitDirectedEdge (Γ := Deck R.val) U W x y) : F x y = G x y := by
    obtain ⟨d,rfl,rfl⟩ := h
    have hc (z : V) (hz : b.deck • z = z) : (d * b.deck * d⁻¹) • (d • z) = d • z := by
      rw [mul_smul,inv_smul_smul,mul_smul,hz]
    have hW : d * b.deck * d⁻¹ ∈ wallStabilizer R.val B L := by
      rw [wallStabilizer_eq_edgeStabilizer R.val B hs L hxy hx hy]
      exact ⟨hc _ hB.1,hc _ hB.2⟩
    rw [hRe,hSe,hR,hS]
    exact terminal_physical_translation b ρ σ P Q hP hQ t d (hL _ hW)
  rcases hOrbits u v ⟨hne,L,hu,hv⟩ with h | h
  · exact hf u v hne hu hv h
  · rw [hr v u,hs' v u,hf v u hne.symm hv hu h]

include hSimple hP hQ in
/-- Two physical retwists of the same size have identical based
transport throughout every connected set on which all incident
lifted cuff holonomies agree. -/
theorem opening_twist_transport_agrees {A : Set ℍ} (hA : IsPreconnected A)
    (hL : ∀ L : LiftedWall R.val B, (A ∩ L.val).Nonempty →
      ∀ d ∈ wallStabilizer R.val B L, ρ.hom d = σ.hom d)
    (u v : V) (hu : (A ∩ componentRegion R.val B u).Nonempty)
    (hv : (A ∩ componentRegion R.val B v).Nonempty) (hT : (T).IsTree) :
    treePathProduct hT F u v = treePathProduct hT G u v := by
  have hs : IsSimpleCut R.val B :=
    ⟨fun _ => hSimple,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  have hf := (original_singleton_physical_weight_properties b D hSimple ρ P hP t).2.1
  have hg := (original_singleton_physical_weight_properties b D hSimple σ Q hQ t).2.1
  let f (x y : V) (_ : (T).Adj x y) := hf x y
  let g (x y : V) (_ : (T).Adj x y) := hg x y
  let M (w : V) := treePathProduct hT F u w = treePathProduct hT G u w
  refine opening_propagate_across_region R.val B hs hA M ?_ hu hv ?_
  · intro L h x y hn hx hy
    have hxy : (T).Adj x y := ⟨hn,L,hx,hy⟩
    unfold M
    rw [treePathProduct_trans hT F f u x y,treePathProduct_trans hT G g u x y,
      treePathProduct_adj hT F f hxy,treePathProduct_adj hT G g hxy,
      terminal_weight_at_wall b D hSimple ρ σ P Q hP hQ t L (hL L h) x y hn hx hy,
      mul_left_inj]
  · unfold M
    rw [treePathProduct_self hT F f,treePathProduct_self hT G g]

end Physical

open WP.V5.Local.BasedCarrier

section Shores

variable {Δ : SurfaceGroup} (q b : PSLAxis Δ)
  (hb : InjOn (projection Δ ∘ b.axis) (Ico 0 b.period))
  (hdis : Disjoint (pslAxisTrace Δ q) (pslAxisTrace Δ b))

local notation "B" => (fun _ : Fin 1 => b)
local notation "Q" => (fun _ : Fin 1 => q)
local notation "V" => Vertex Δ B
local notation "T" => dualGraph Δ B

include hdis in
private theorem terminal_wall_avoids_axis (L : LiftedWall Δ B) :
    L.val ⊆ cutOpen Δ Q := by
  intro z hz
  change projection Δ z ∉ ⋃ i, pslAxisTrace Δ (Q i)
  intro h
  obtain ⟨_,h⟩ := mem_iUnion.mp h
  apply Set.disjoint_left.mp hdis h
  obtain ⟨i,d,he⟩ := L.property
  have he' : orderedLiftedWall Δ B i d = L := Subtype.ext he.symm
  have hu := orderedLiftedWall_projection Δ B i d
  rw [he'] at hu
  exact hu.subset (mem_image_of_mem _ hz)

include hdis in
private theorem terminal_incident_stabilizer (c : Vertex Δ Q) (L : LiftedWall Δ B)
    (h : (componentRegion Δ Q c ∩ L.val).Nonempty) :
    wallStabilizer Δ B L ≤ componentStabilizer Δ Q c := by
  obtain ⟨z,hz,hzL⟩ := h
  have hL : L.val ⊆ componentRegion Δ Q c := by
    obtain ⟨p,hp,hp'⟩ := native_lifted_wall_isLine Δ B L
    have hh : IsPreconnected L.val := hp' ▸ isPreconnected_range hp.continuous
    rw [componentRegion_eq_componentIn Δ Q c ⟨z,hz.1⟩ hz.2]
    exact hh.subset_connectedComponentIn hzL (terminal_wall_avoids_axis q b hdis L)
  intro g hg
  apply mem_componentStabilizer_of_point Δ Q c g z hz
  apply hL
  rw [mem_wallStabilizer_iff_move] at hg
  have hmove : (g : PSL2) • z ∈ (moveWall Δ B g L).val := ⟨z,hzL,rfl⟩
  rwa [hg] at hmove

include hdis in
private theorem terminal_not_wall_period (L : LiftedWall Δ B) :
    q.deck ∉ wallStabilizer Δ B L := by
  intro h
  obtain ⟨i,d,hL⟩ := L.property
  rw [wallStabilizer_eq_primitive_zpowers Δ B L i d hL] at h
  obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp h
  have hn : m ≠ 0 := by
    intro he
    rw [he,zpow_zero] at hm
    exact axial_ne_one (WP.V5.Local.CuspLabels.axis_isAxial q) (congrArg Subtype.val hm.symm)
  let p (t : ℝ) := (d : PSL2) • b.axis t
  let g := (d : PSL2) * (b.deck : PSL2) * (d : PSL2)⁻¹
  have ht (t : ℝ) : g • p t = p (t + b.period) := by
    simp only [p,g,mul_smul,inv_smul_smul,b.translates]
  have hg : g ^ m = (q.deck : PSL2) := by
    simpa only [Subgroup.coe_zpow,Subgroup.coe_mul,Subgroup.coe_inv,g] using congrArg Subtype.val hm
  have he := bc_axial_powers_axisSet g p ((isometry_smul ℍ (d : PSL2)).comp b.isometry)
    b.period b.period_pos ht m hn
  rw [hg,axisSet_eq_range _ _ q.isometry q.period q.period_pos q.translates] at he
  have hp : q.axis 0 ∈ L.val := by
    rw [hL,←Set.range_comp]
    exact he.subset (mem_range_self 0)
  have hc := terminal_wall_avoids_axis q b hdis L hp
  exact hc (mem_iUnion.mpr ⟨0,mem_image_of_mem _ (mem_range_self 0)⟩)

private theorem terminal_walk_step {X : Type} {G : SimpleGraph X} {x y : X}
    (w : G.Walk x y) (h : x ≠ y) : ∃ z, G.Adj x z := by
  cases w with
  | nil => exact (h rfl).elim
  | cons he _ => exact ⟨_,he⟩

include hb hdis in
/-- A based cuff disjoint from the cut fixes exactly one chamber,
containing its whole lifted axis. -/
theorem opening_unique_disjoint_chamber :
    ∃ c : V, range q.axis ⊆ componentRegion Δ B c ∧ q.deck • c = c ∧
      ∀ d : V, q.deck • d = d → d = c := by
  have hs : IsSimpleCut Δ B :=
    ⟨fun _ => hb,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  have hin : range q.axis ⊆ cutOpen Δ B := by
    intro z hz he
    obtain ⟨_,hu⟩ := mem_iUnion.mp he
    exact Set.disjoint_left.mp hdis (mem_image_of_mem _ hz) hu
  let z : CutPoint Δ B := ⟨q.axis 0,hin (mem_range_self 0)⟩
  let c : V := ConnectedComponents.mk z
  have hc : range q.axis ⊆ componentRegion Δ B c := by
    rw [componentRegion_eq_componentIn Δ B c z rfl]
    exact (isPreconnected_range q.isometry.continuous).subset_connectedComponentIn
      (mem_range_self 0) hin
  have hf : q.deck • c = c := by
    apply mem_componentStabilizer_of_point Δ B c q.deck (q.axis 0) (hc (mem_range_self 0))
    rw [q.translates]
    exact hc (mem_range_self _)
  refine ⟨c,hc,hf,fun d hd => ?_⟩
  by_contra hne
  obtain ⟨hTree,hAdj,_,_,_⟩ := WP.V5.Local.CutTree.Classical.dual_cut_tree Δ B hs
  let A : (T) ≃g (T) := ⟨componentAction Δ B q.deck,fun {x y} => hAdj q.deck x y⟩
  have hp : ((T).induce {v | A v = v}).Connected :=
    TreeActions.connected_fixed_vertices (T) hTree A ⟨c,hf⟩
  let u : {v | A v = v} := ⟨d,hd⟩
  let v : {v | A v = v} := ⟨c,hf⟩
  obtain ⟨w⟩ := hp.preconnected u v
  obtain ⟨r,hr⟩ := terminal_walk_step w (fun he => hne (congrArg Subtype.val he))
  have hr' : (T).Adj d r.val := hr
  obtain ⟨hne,L,hdL,hrL⟩ := hr'
  apply terminal_not_wall_period q b hdis L
  rw [wallStabilizer_eq_edgeStabilizer Δ B hs L hne hdL hrL]
  exact ⟨hd,r.property⟩

end Shores

open WP.V5.Local.FN hiding componentRegion componentStabilizer wallStabilizer
open WP.V5.Local.ParabolicCut (nonaxial_fixes_component)
open WP.V5.Local.CuspLabels (parabolic_not_axial)

section Gauge

variable {R : CofiniteSurfaceGroup} (q b : PSLAxis R.val) (D : CutSides b)
  (hb : InjOn (projection R.val ∘ b.axis) (Ico 0 b.period))
  (hdis : Disjoint (pslAxisTrace R.val q) (pslAxisTrace R.val b))

local notation "B" => (fun _ : Fin 1 => b)
local notation "C" => (fun _ : Fin 1 => q)
local notation "U" => (actualSingleCutComponentEquiv R.val b D.left)
local notation "V" => Vertex R.val B
local notation "T" => dualGraph R.val B

include hb in
private theorem terminal_normalize_twist (ρ τ : FN.Representation R) (P : SL(2, ℝ)) (t : ℝ)
    (hTw : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D ρ τ P t) ∨
      ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S ρ τ P t)
    (u : V) (hT : (T).IsTree) :
    let w := original_singleton_physical_weight b D ρ P t
    ∃ k : PSL2, ∀ d : Deck R.val,
      k * τ.hom d * k⁻¹ = treePathProduct hT w u (d • u) * ρ.hom d := by
  intro w
  have hP : NormalizesImageAxis ρ b.deck P := by
    rcases hTw with h | ⟨_,_,h⟩
    · exact h.2.1
    · exact h.1
  obtain ⟨_,_,hAct,_⟩ := actual_single_cuff_tree_readout R.val b D hb
  obtain ⟨_,hτ⟩ := original_singleton_tree_reads_raw_physical_twist b D hb ρ τ P t hTw
  obtain ⟨_,hInv,hCov,_⟩ := original_singleton_physical_weight_properties b D hb ρ P hP t
  let I (x y : V) (_ : (T).Adj x y) := hInv x y
  let J (d : Deck R.val) (x y : V) (_ : (T).Adj x y) := hCov d x y
  refine ⟨treePathProduct hT w u U,fun d => ?_⟩
  rw [hτ]
  exact (treeRetwistDeck_change_base hT hAct ρ.hom w I J u U d).symm

include hb hdis in
private theorem terminal_shared_chamber (H : FN.CutComponent q)
    (hH : range q.axis ⊆ frontier (FN.componentRegion q H))
    (r : Deck R.val) (hr : r ≠ 1) (hrp : IsParabolicPSL (r : PSL2))
    (hs : q.deck * r ≠ 1) (hsp : IsParabolicPSL ((q.deck * r : Deck R.val) : PSL2)⁻¹) :
    ∃ u : V, r • u = u ∧ q.deck • u = u ∧
      (FN.componentRegion q H ∩ componentRegion R.val B u).Nonempty := by
  have hB : IsSimpleCut R.val B :=
    ⟨fun _ => hb,fun u v h => (h (Subsingleton.elim u v)).elim⟩
  obtain ⟨u,hu,hq,hUniq⟩ := opening_unique_disjoint_chamber q b hb hdis
  have hR := nonaxial_fixes_component R.val B r hr (parabolic_not_axial hrp)
  obtain ⟨v,hv⟩ := nonaxial_fixes_component R.val B (q.deck*r)⁻¹ (inv_ne_one.mpr hs)
    (parabolic_not_axial hsp)
  have hv' : componentAction R.val B (q.deck*r) v = v := by
    rw [map_inv] at hv
    have hh := congrArg (componentAction R.val B (q.deck*r)) hv
    rwa [←Equiv.Perm.mul_apply,mul_inv_cancel,Equiv.Perm.one_apply,eq_comm] at hh
  obtain ⟨w,hw,hw'⟩ := bc_original_cut_common_fixed_of_product R.val B hB q.deck r
    ⟨u,hq⟩ hR ⟨v,hv'⟩
  have hw₀ : w = u := hUniq w hw
  subst w
  refine ⟨u,hw',hq,?_⟩
  have hc := frontier_subset_closure (hH (mem_range_self 0))
  obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.mp hc _ ((componentRegion_isOpen R.val B u).mem_nhds
    (hu (mem_range_self 0)))
  exact ⟨z,hz',hz⟩

set_option maxHeartbeats 1300000 in
-- The two normalized based physical holonomies are read on the same marked cut tree.
include hb hdis in
/-- For a waist disjoint from the terminal cuff, the two twists may
be framed to fix the original distinguished root and to agree on the
entire opposite chamber whenever the starting holonomies agree there. -/
theorem opening_disjoint_twist_gauge (H : FN.CutComponent q)
    (hH : range q.axis ⊆ frontier (FN.componentRegion q H))
    (r : Deck R.val) (hr : r ≠ 1) (hrp : IsParabolicPSL (r : PSL2))
    (hs : q.deck * r ≠ 1) (hsp : IsParabolicPSL ((q.deck * r : Deck R.val) : PSL2)⁻¹)
    (ρ σ τ υ : FN.Representation R) (P Q : SL(2, ℝ)) (t : ℝ)
    (he : ∀ d ∈ FN.componentStabilizer q H, ρ.hom d = σ.hom d)
    (hτ : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D ρ τ P t) ∨
      ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S ρ τ P t)
    (hυ : (SeparatingPresentation.{0} D ∧ SeparatingTwistRelation D σ υ Q t) ∨
      ∃ S : NonseparatingSides D, NonseparatingPresentation.{0} S ∧
        NonseparatingTwistRelation S σ υ Q t) :
    ∃ k l : PSL2, k * τ.hom r * k⁻¹ = ρ.hom r ∧ l * υ.hom r * l⁻¹ = σ.hom r ∧
      k * τ.hom q.deck * k⁻¹ = ρ.hom q.deck ∧
      ∀ d ∈ FN.componentStabilizer q H, k * τ.hom d * k⁻¹ = l * υ.hom d * l⁻¹ := by
  obtain ⟨u,hu,hq,hA⟩ := terminal_shared_chamber q b hb hdis H hH r hr hrp hs hsp
  obtain ⟨hT,_⟩ := actual_single_cuff_tree_readout R.val b D hb
  obtain ⟨k,hk⟩ := terminal_normalize_twist b D hb ρ τ P t hτ u hT
  obtain ⟨l,hl⟩ := terminal_normalize_twist b D hb σ υ Q t hυ u hT
  have hP : NormalizesImageAxis ρ b.deck P := by
    rcases hτ with h | ⟨_,_,h⟩
    · exact h.2.1
    · exact h.1
  have hQ : NormalizesImageAxis σ b.deck Q := by
    rcases hυ with h | ⟨_,_,h⟩
    · exact h.2.1
    · exact h.1
  have hf := (original_singleton_physical_weight_properties b D hb ρ P hP t).2.1
  have hg := (original_singleton_physical_weight_properties b D hb σ Q hQ t).2.1
  refine ⟨k,l,?_,?_,?_,fun d hd => ?_⟩
  · rw [hk,hu,treePathProduct_self hT _ (fun x y _ => hf x y),one_mul]
  · rw [hl,hu,treePathProduct_self hT _ (fun x y _ => hg x y),one_mul]
  · rw [hk,hq,treePathProduct_self hT _ (fun x y _ => hf x y),one_mul]
  let c := actualSingleCutComponentEquiv R.val q H
  have hC : IsPreconnected (FN.componentRegion q H) := by
    rw [←actualSingleCutComponentEquiv_region]
    obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
    rw [componentRegion_eq_componentIn R.val C c z hz]
    exact isPreconnected_connectedComponentIn
  have hV : (FN.componentRegion q H ∩ componentRegion R.val B (d • u)).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := hA
    have hZ : (d : PSL2) • z ∈ FN.componentRegion q H := by
      have hh : (fun y : ℍ => (d : PSL2) • y) '' FN.componentRegion q H = FN.componentRegion q H :=
        hd
      exact hh.subset ⟨z,hz,rfl⟩
    refine ⟨_,hZ,?_⟩
    change (d : PSL2) • z ∈ componentRegion R.val B (componentAction R.val B d u)
    rw [componentRegion_move]
    exact ⟨z,hz',rfl⟩
  have hL (L : LiftedWall R.val B) (h : (FN.componentRegion q H ∩ L.val).Nonempty)
      (g : Deck R.val) (hg : g ∈ wallStabilizer R.val B L) : ρ.hom g = σ.hom g := by
    rw [←actualSingleCutComponentEquiv_region] at h
    apply he
    rw [←actualSingleCutComponentEquiv_stabilizer]
    exact terminal_incident_stabilizer q b hdis c L h hg
  rw [hk,hl,he d hd,opening_twist_transport_agrees b D hb ρ σ P Q hP hQ t hC hL u
    (d • u) hA hV hT]


include hb hdis in
/-- Each disjoint cuff has a based translate inside the opposite
chamber. In particular its physical length agrees in the two markings. -/
theorem opening_disjoint_cuff_inside (H : FN.CutComponent q)
    (hH : range q.axis ⊆ frontier (FN.componentRegion q H))
    (r : Deck R.val) (hr : r ≠ 1) (hrp : IsParabolicPSL (r : PSL2))
    (hs : q.deck * r ≠ 1) (hsp : IsParabolicPSL ((q.deck * r : Deck R.val) : PSL2)⁻¹)
    (hgen : ∀ M : Subgroup (Deck R.val), FN.componentStabilizer q H ≤ M → r ∈ M → M = ⊤)
    (D' : CutSides b) :
    ∃ d : Deck R.val, d * b.deck * d⁻¹ ∈ FN.componentStabilizer q H := by
  obtain ⟨u,hu,_,hA⟩ := terminal_shared_chamber q b hb hdis H hH r hr hrp hs hsp
  let c := actualSingleCutComponentEquiv R.val q H
  let A := componentRegion R.val C c
  rw [←actualSingleCutComponentEquiv_region] at hA
  have hC : IsPreconnected A := by
    obtain ⟨z,hz⟩ := ConnectedComponents.surjective_coe c
    unfold A
    rw [componentRegion_eq_componentIn R.val C c z hz]
    exact isPreconnected_connectedComponentIn
  have hw : ∃ L : LiftedWall R.val B, (A ∩ L.val).Nonempty := by
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := hA
    have hu' : A ⊆ componentRegion R.val B u := by
      rw [componentRegion_eq_componentIn R.val B u ⟨z,hz'.1⟩ hz'.2]
      apply hC.subset_connectedComponentIn hz
      intro w hw
      rcases terminal_wall_or_chamber R.val B w with ⟨_,hh⟩ | ⟨L,hh⟩
      · exact hh.1
      · exact (hn ⟨L,w,hw,hh⟩).elim
    have hall : componentStabilizer R.val B u = ⊤ := by
      apply hgen _ _ hu
      intro d hd
      apply mem_componentStabilizer_of_point R.val B u d z hz'
      have hmove : (fun y : ℍ => (d : PSL2) • y) '' A = A := by
        unfold A c
        rw [actualSingleCutComponentEquiv_region]
        exact hd
      exact hu' (hmove.subset ⟨z,hz,rfl⟩)
    exact actual_bc_single_cuff_no_global_fixed_chamber R.val b D' hb
      (WP.V5.Stage1.NativeQuotient.quotientGeometrySpecification R.val) R.property u
      (fun d => show d ∈ componentStabilizer R.val B u from hall.symm ▸ Subgroup.mem_top d)
  obtain ⟨L,hL⟩ := hw
  obtain ⟨i,d,he⟩ := L.property
  refine ⟨d,?_⟩
  rw [←actualSingleCutComponentEquiv_stabilizer]
  apply terminal_incident_stabilizer q b hdis c L hL
  rw [wallStabilizer_eq_primitive_zpowers R.val B L i d he]
  exact Subgroup.mem_zpowers _

end Gauge

open WP.V5.Local.Statements
open WP.V5.Local.FN hiding componentRegion componentStabilizer wallStabilizer
open WP.V5.Local.CoreMarking (physicalLength_conjugate)

section Joint

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (D : ReferencePants R P 0) (j : Fin (pantsDimension 0 n)) (r : Deck R.val)
  (H : FN.CutComponent (D.axis j))

/-- A terminal cuff, the adjacent chamber away from the distinguished
root, and the two parabolic based peripheral holonomies on the root side. -/
def OpeningTerminalCut : Prop :=
  let q := D.axis j
  let S := D.sides j
  SeparatingPresentation.{0} S ∧
  ((H = S.left ∧ r ∈ FN.componentStabilizer q S.right) ∨
    (H = S.right ∧ r ∈ FN.componentStabilizer q S.left)) ∧
  r ≠ 1 ∧ IsParabolicPSL (r : PSL2) ∧ q.deck * r ≠ 1 ∧
  IsParabolicPSL ((q.deck * r : Deck R.val) : PSL2)⁻¹ ∧
  ∀ M : Subgroup (Deck R.val), FN.componentStabilizer q H ≤ M → r ∈ M → M = ⊤

private theorem terminal_opposite_region (h : OpeningTerminalCut D j r H) :
    range (D.axis j).axis ⊆ frontier (FN.componentRegion (D.axis j) H) ∧
    (D.axis j).deck ∈ FN.componentStabilizer (D.axis j) H := by
  have he : (D.axis j).deck ∈ FN.wallStabilizer (D.axis j) := by
    rw [(D.sides j).edgeCyclic]
    exact Subgroup.mem_zpowers _
  rcases h.2.1 with ⟨hl,_⟩ | ⟨hr,_⟩
  · rw [hl]
    exact ⟨(D.sides j).leftFrontier,(D.sides j).edgeLeft he⟩
  · rw [hr]
    exact ⟨(D.sides j).rightFrontier,(D.sides j).edgeRight he⟩

/-- All cuff lengths agree for markings identical on the opposite
chamber, including the terminal cuff itself. -/
theorem opening_terminal_all_lengths (h : OpeningTerminalCut D j r H)
    (ρ σ : FN.Representation R)
    (he : ∀ d ∈ FN.componentStabilizer (D.axis j) H, ρ.hom d = σ.hom d)
    (i : Fin (pantsDimension 0 n)) :
    physicalLength (ρ.hom (D.axis i).deck) = physicalLength (σ.hom (D.axis i).deck) := by
  obtain ⟨hH,hq⟩ := terminal_opposite_region D j r H h
  by_cases hij : j = i
  · subst i
    rw [he _ hq]
  obtain ⟨_,_,hr,hrp,hs,hsp,hgen⟩ := h
  obtain ⟨d,hd⟩ := opening_disjoint_cuff_inside (D.axis j) (D.axis i) (D.simple i)
    (D.disjoint j i hij) H hH r hr hrp hs hsp hgen (D.sides i)
  have he' := congrArg physicalLength (he _ hd)
  simpa only [map_mul,map_inv,physicalLength_conjugate] using he'

set_option maxHeartbeats 1300000 in
-- On the terminal cuff itself the two physical translations coincide.
/-- Physical twists by equal amounts in the cusped and mixed spaces
can be conjugated to fix the two based root holonomies while retaining
the exact same representation on the opposite side. -/
theorem opening_terminal_all_twists (h : OpeningTerminalCut D j r H)
    {L : Fin n → ℝ} (ρ τ : MarkedRepresentation P)
    (σ υ : BorderedWP.MarkedRepresentation P L)
    (he : ∀ d ∈ FN.componentStabilizer (D.axis j) H, ρ.val.hom d = σ.val.hom d)
    (i : Fin (pantsDimension 0 n)) (t : ℝ)
    (hτ : FN.PhysicalTwistRelation D i ρ τ t)
    (hυ : BorderedWP.PhysicalTwistRelation D i σ υ t) :
    ∃ k l : PSL2, k * τ.val.hom r * k⁻¹ = ρ.val.hom r ∧ l * υ.val.hom r * l⁻¹ = σ.val.hom r ∧
      k * τ.val.hom (D.axis j).deck * k⁻¹ = ρ.val.hom (D.axis j).deck ∧
      ∀ d ∈ FN.componentStabilizer (D.axis j) H,
        k * τ.val.hom d * k⁻¹ = l * υ.val.hom d * l⁻¹ := by
  obtain ⟨hH,hq⟩ := terminal_opposite_region D j r H h
  obtain ⟨X,hX⟩ := hτ
  obtain ⟨Y,hY⟩ := hυ
  by_cases hij : j = i
  · subst i
    rcases hX with ⟨_,hX⟩ | ⟨S,_,_⟩
    case inr => exact (h.1.1 _ S.sideImage).elim
    rcases hY with ⟨_,hY⟩ | ⟨S,_,_⟩
    case inr => exact (h.1.1 _ S.sideImage).elim
    have hu := he _ hq
    have hXY : physicalAxisTranslation X t = physicalAxisTranslation Y t := by
      apply actual_twist_translation_eq_of_normalizations _ _ _ hX.1.1
      rw [←hX.1.2,hu,←hY.1.2]
    have hw : (D.axis j).deck ∈ FN.wallStabilizer (D.axis j) := by
      rw [(D.sides j).edgeCyclic]
      exact Subgroup.mem_zpowers _
    rcases h.2.1 with ⟨hL,hr⟩ | ⟨hR,hr⟩
    · subst H
      refine ⟨(physicalAxisTranslation X t)⁻¹,(physicalAxisTranslation Y t)⁻¹,?_,?_,?_,
        fun d hd => ?_⟩
      · rw [show τ.val.hom r = _ from hX.2.2 ⟨r,hr⟩]
        group
      · rw [show υ.val.hom r = _ from hY.2.2 ⟨r,hr⟩]
        group
      · rw [show τ.val.hom (D.axis j).deck = _ from hX.2.2 ⟨_,(D.sides j).edgeRight hw⟩]
        group
      · rw [show τ.val.hom d = ρ.val.hom d from hX.2.1 ⟨d,hd⟩,
          show υ.val.hom d = σ.val.hom d from hY.2.1 ⟨d,hd⟩,he d hd,hXY]
    · subst H
      refine ⟨1,1,?_,?_,?_,fun d hd => ?_⟩
      · simpa only [one_mul,inv_one,mul_one] using hX.2.1 ⟨r,hr⟩
      · simpa only [one_mul,inv_one,mul_one] using hY.2.1 ⟨r,hr⟩
      · simpa only [one_mul,inv_one,mul_one] using hX.2.1 ⟨_,(D.sides j).edgeLeft hw⟩
      · have hx : τ.val.hom d = physicalAxisTranslation X t * ρ.val.hom d *
            (physicalAxisTranslation X t)⁻¹ := hX.2.2 ⟨d,hd⟩
        have hy : υ.val.hom d = physicalAxisTranslation Y t * σ.val.hom d *
            (physicalAxisTranslation Y t)⁻¹ := hY.2.2 ⟨d,hd⟩
        rw [hx,hy,he d hd,hXY]
  obtain ⟨_,_,hr,hrp,hs,hsp,_⟩ := h
  exact opening_disjoint_twist_gauge (D.axis j) (D.axis i) (D.sides i) (D.simple i)
    (D.disjoint j i hij) H hH r hr hrp hs hsp ρ.val σ.val τ.val υ.val X Y t he hX hY

end Joint

end WP.V5.Brownian.BC.FiniteForestGeometry
