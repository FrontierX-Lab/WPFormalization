import Papers.WP.Proof.Spectral.FixedEnergy.IntersectingWaistSupport
import Papers.WP.Proof.Critical.TrueCutRecording.Window
import Papers.WP.Proof.Critical.ShortConfigurationRecordingSelectedCutFibers

/-! The recorded component is indexed by the same physical window and
same descriptor as the fixed-type carrier expectation in (S.12). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

universe u v w z

namespace WP.V5.Stage1.FixedEnergy

open Set Finset Filter MeasureTheory WP.External WP.External.HyperbolicPacking
open WP.External.ShortFillingGeometry WP.External.ShortActualCutRealizationGeometry
open WP.External.ShortBorderedLoopGeometry WP.External.ShortBorderedPeripheralGeometry
open WP.Critical WP.Critical.ShortConfiguration WP.Critical.PrimitivePacking
open WP.V5.Stage1.ActualTupleCut WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.TrueCutRecording WP.V5.Stage1.OriginalMarkedCut
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups Classical BigOperators ENNReal _root_.Topology

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)

private theorem component_mk_eq_transport {Z : Type*} [TopologicalSpace Z]
    {U V : Set Z} (hUV : U = V) {x y : Z}
    (hx : x ∈ U) (hy : y ∈ U) :
    ConnectedComponents.mk (⟨x,hx⟩ : U) = ConnectedComponents.mk (⟨y,hy⟩ : U) ↔
      ConnectedComponents.mk (⟨x,hUV ▸ hx⟩ : V) = ConnectedComponents.mk (⟨y,hUV ▸ hy⟩ : V) := by
  subst V
  rfl

variable {g n : ℕ} (X : G.Moduli g n (fun _ => 0))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "l" => chosenSourceLift (BorderedGeometry.surface B)

variable (β : Fin n ≃ ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

private theorem window_sourceComplement_eq {r : ℕ} {W : ℝ}
    {κ : Fin r → H.Primitive g n X} (σ : Window B r W)
    (hσ : ∀ e, σ.val e = A.primitiveEquiv g n X (κ e)) :
    sourceComplement B hc l (nativeTuple B hc l σ) = cutComplement A κ := by
  ext x
  simp only [sourceComplement, sourceCurve, nativeTuple, cutComplement, Set.mem_ofPred_eq,
    Equiv.symm_apply_apply, hσ]

/-- The positive physical cut sizes, original ordered windows, and roots
of Euler complexity at least two and at most the fixed pair budget. -/
structure IntersectingPantsRootRecord (S : BorderedGeometry.{u,v})
    (complete : S.surface.domain = univ) {m : ℕ}
    (labels : Fin m ≃ ParabolicCuspClass (chosenSourceLift S.surface).group) (L : ℝ) where
  size : ℕ
  size_pos : 1 ≤ size
  size_le : size < Nat.ceil (2 * L / Real.pi) + 3
  window : Window S size (4 * L)
  vertex : Fin (descriptor S complete (chosenSourceLift S.surface) labels window).components
  star : ∀ e : Fin size, ∃ b : Fin 2,
    (descriptor S complete (chosenSourceLift S.surface) labels window).edgeVertex (e,b) = vertex
  complexity_lower :
    2 ≤ (piece S complete (chosenSourceLift S.surface) labels window vertex).model.negativeEuler
  complexity_upper :
    (Nat.cast (piece S complete (chosenSourceLift S.surface) labels window vertex).model.negativeEuler : ℝ) ≤
      2 * L / Real.pi

abbrev IntersectingPantsPair (L : ℝ) :=
  {γ : Fin 2 → H.Primitive g n X // (∀ i, γ i ∈ H.shortPlanar X 2 L) ∧
    Function.Injective γ ∧ ¬T.disjoint (γ 0) (γ 1)}

instance intersectingPantsPairFinite (L : ℝ) : Finite (IntersectingPantsPair T X L) := by
  let f : IntersectingPantsPair T X L → (Fin 2 → ↥(H.shortPlanar X 2 L)) :=
    fun γ i => ⟨γ.val i,γ.property.1 i⟩
  exact Finite.of_injective f (fun p q e => Subtype.ext (funext (fun i =>
    congrArg Subtype.val (congrFun e i))))

/-- Both original waist traces lie in the physical open recorded piece. -/
def rootRecordContainsPair (L : ℝ) (a : IntersectingPantsRootRecord B hc β L)
    (γ : IntersectingPantsPair T X L) : Prop :=
  let Q := piece (A.model g n X) (AC.complete_domain g n X)
    (chosenSourceLift (A.model g n X).surface) β a.window a.vertex
  ∀ i : Fin 2, (B).curves.trace (A.primitiveEquiv g n X (γ.val i)) ⊆
    Q.point '' intrinsicInterior Q.model

include Cuts in
/-- A physical marked star cut is the same geometric cut in the canonical
window used for integration. This retains the ambient open component and
all physical half-side incidences. -/
theorem actual_star_cut_native_match {r : ℕ} {W : ℝ}
    (κ : Fin r → H.Primitive g n X) (o : T.Orbit g n r) (hκ : T.orbitMem o X κ)
    (hlen : (∑ e, H.length (κ e)) ≤ W) (c : Fin (T.cut o).components)
    (hstar : ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c) :
    ∃ (σ : Window B r W) (c' : Fin (descriptor B hc l β σ).components),
      (∀ e, σ.val e = A.primitiveEquiv g n X (κ e)) ∧
      ((Cuts.cut o X κ hκ).piece c).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model =
        (piece B hc l β σ c').point '' intrinsicInterior (piece B hc l β σ c').model ∧
      ((Cuts.cut o X κ hκ).piece c).model.negativeEuler =
        (piece B hc l β σ c').model.negativeEuler ∧
      (∀ e : Fin r, ∃ b : Fin 2, (descriptor B hc l β σ).edgeVertex (e,b) = c') := by
  let R := Cuts.cut o X κ hκ
  let σ : Window B r W := ⟨fun e => A.primitiveEquiv g n X (κ e),
    (A.primitiveEquiv g n X).injective.comp (T.orbit_injective o X κ hκ),
    fun e => (AC.simple_iff g n X (κ e)).mp (T.orbit_simple o X κ hκ e),
    fun e f hef => (AC.disjoint_iff g n X (κ e) (κ f)
      ((T.orbit_injective o X κ hκ).ne hef)).mp (T.orbit_disjoint o X κ hκ e f hef),
    fun e => (A.length_eq g n X (κ e)).trans_le
      ((Finset.single_le_sum (fun j _ => (H.length_pos (κ j)).le) (Finset.mem_univ e)).trans hlen)⟩
  let N := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  let D := descriptor B hc l β σ
  let index := sourceComponentIndex B hc l N hi hs hd β
  have hcomp : sourceComplement B hc l N = cutComplement A κ :=
    window_sourceComplement_eq A T AC X σ (fun _ => rfl)
  obtain ⟨x,hx⟩ := WP.V5.Stage1.OriginalIntersections.cut_piece_intrinsicInterior_nonempty R c
  have hxR : (R.piece c).point x ∈ (R.piece c).point '' intrinsicInterior (R.piece c).model :=
    ⟨x,hx,rfl⟩
  let x₀ := (R.piece c).point x
  have hx' : ∃ hx : x₀ ∈ cutComplement A κ,
      R.componentEquiv (ConnectedComponents.mk ⟨x₀,hx⟩) = c :=
    by simpa only [R.image_eq, Set.mem_ofPred_eq, x₀] using hxR
  obtain ⟨hxCut,hxC⟩ := hx'
  have hxNat : x₀ ∈ sourceComplement B hc l N := hcomp.symm ▸ hxCut
  let c' : Fin D.components := index (ConnectedComponents.mk ⟨x₀,hxNat⟩)
  let Q := piece B hc l β σ c'
  have hRimage : (R.piece c).point '' intrinsicInterior (R.piece c).model =
      Q.point '' intrinsicInterior Q.model := by
    calc
      _ = {p | ∃ hp : p ∈ cutComplement A κ,
          R.componentEquiv (ConnectedComponents.mk ⟨p,hp⟩) = c} := R.image_eq c
      _ = {p | ∃ hp : p ∈ sourceComplement B hc l N,
          index (ConnectedComponents.mk ⟨p,hp⟩) = c'} := by
        ext y
        constructor
        · rintro ⟨hy,hyc⟩
          have hy' : y ∈ sourceComplement B hc l N := hcomp.symm ▸ hy
          refine ⟨hy',congrArg index ?_⟩
          apply (component_mk_eq_transport hcomp hy' hxNat).mpr
          apply R.componentEquiv.injective
          exact hyc.trans hxC.symm
        · rintro ⟨hy,hyc⟩
          have hy' : y ∈ cutComplement A κ := hcomp ▸ hy
          refine ⟨hy',?_⟩
          rw [←hxC]
          apply congrArg R.componentEquiv
          apply (component_mk_eq_transport hcomp hy hxNat).mp
          exact index.injective hyc
      _ = _ := (pieceAt_image B hc l N hi hs hd β c').symm
  have hQregion : WP.External.ShortIntrinsicRegionGeometry.IntrinsicRegionData B Q :=
    pieceAt_region B hc l N hi hs hd β c'
  have hE : (R.piece c).model.negativeEuler = Q.model.negativeEuler := by
    apply negativeEuler_eq_of_area_eq
    rw [←(Cuts.region o X κ hκ c).area_image,hRimage,hQregion.area_image]
  have hQstar (e : Fin r) : ∃ b : Fin 2, D.edgeVertex (e,b) = c' := by
    obtain ⟨b,hb⟩ := hstar e
    let j := (R.halfSideEquiv c).symm ⟨(e,b),hb⟩
    have hj : (R.halfSideEquiv c j).val.1 = e := by simp [j]
    let δ := σ.val e
    have hsub : (B).curves.trace δ ⊆ frontier (Q.point '' intrinsicInterior Q.model) := by
      rw [←hRimage,(Cuts.region o X κ hκ c).frontier_image]
      intro p hp
      exact mem_iUnion.mpr ⟨j,by rw [R.boundary_eq c j,hj]; exact hp⟩
    have hm : δ ∈ WP.V5.CarrierCut.boundaryCatalogue B Q := by
      apply primitive_mem_of_trace_subset_union B hc l
      rw [boundary_catalogue_trace_union, ←hQregion.frontier_image]
      exact hsub
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp hm
    let t := OriginalMarkedCut.halfSideEquiv B hc l N hi hs hd β c' i
    have ht : Q.primitiveProjection (Q.boundary.curve i) = sourceCurve B hc l N t.val.1 :=
      OriginalMarkedCut.boundary_eq B hc l N hi hs hd β c' i
    change Q.primitiveProjection (Q.boundary.curve i) = δ at he
    rw [he] at ht
    have hslot : e = t.val.1 := σ.property.1 (by simpa [δ, N, nativeTuple, sourceCurve, t] using ht)
    exact ⟨t.val.2,by rw [hslot]; exact t.property⟩
  exact ⟨σ,c',fun _ => rfl,hRimage,hE,hQstar⟩

include Cuts in
/-- A bounded actual physical star cut defines a canonical marked root
and retains its open component on the same source surface. -/
theorem actual_star_cut_native_root {r : ℕ} {L : ℝ} (hr : 1 ≤ r)
    (κ : Fin r → H.Primitive g n X) (o : T.Orbit g n r) (hκ : T.orbitMem o X κ)
    (hlen : (∑ e, H.length (κ e)) ≤ 4 * L) (c : Fin (T.cut o).components)
    (hstar : ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c)
    (hE2 : 2 ≤ ((Cuts.cut o X κ hκ).piece c).model.negativeEuler)
    (hK : (Nat.cast ((Cuts.cut o X κ hκ).piece c).model.negativeEuler : ℝ) ≤ 2 * L / Real.pi) :
    ∃ a : IntersectingPantsRootRecord B hc β L,
      ((Cuts.cut o X κ hκ).piece c).point '' intrinsicInterior ((Cuts.cut o X κ hκ).piece c).model =
        (piece B hc l β a.window a.vertex).point ''
          intrinsicInterior (piece B hc l β a.window a.vertex).model := by
  obtain ⟨σ,c',_hσ,hRimage,hE,hQstar⟩ :=
    actual_star_cut_native_match A T AC Cuts X β κ o hκ hlen c hstar
  let N := nativeTuple B hc l σ
  let hi := nativeTuple_injective B hc l σ
  let hs := nativeTuple_simple B hc l σ
  let hd := nativeTuple_disjoint B hc l σ
  let D := descriptor B hc l β σ
  let Q := piece B hc l β σ c'
  have hrBound : r < Nat.ceil (2 * L / Real.pi) + 3 := by
    let d := fun e : Fin r => ((e,(hQstar e).choose) : Fin r × Fin 2)
    let f : Fin r → {e : Fin r × Fin 2 // D.edgeVertex e = c'} :=
      fun e => ⟨d e,(hQstar e).choose_spec⟩
    have hinj : Function.Injective f := fun e j h => congrArg (fun p => p.val.1) h
    have hk := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hk
    change r ≤ CutGraphData.degree D c' at hk
    have hb := pieceAt_boundaries B hc l N hi hs hd β c'
    change Q.model.boundaries = CutGraphData.degree D c' at hb
    have hbEuler := Q.model.euler_eq
    have he' : (Nat.cast Q.model.negativeEuler : ℝ) ≤ 2 * L / Real.pi := by rwa [←hE]
    have he : Q.model.negativeEuler ≤ Nat.ceil (2 * L / Real.pi) := by
      exact_mod_cast he'.trans (Nat.le_ceil _)
    omega
  exact ⟨⟨r,hr,hrBound,σ,c',hQstar,by rwa [←hE],by rwa [←hE]⟩, hRimage⟩

include Cuts in
/-- Each ordered pair is recorded in an actual canonical cut window.
The same open component is used in the actual cut witness and in (S.12). -/
theorem exists_actual_intersecting_pants_root_record
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (L : ℝ) (hg : Nat.ceil (2 * L / Real.pi) + 3 ≤ g)
    (γ : IntersectingPantsPair T X L) :
    ∃ a : IntersectingPantsRootRecord B hc β L,
      rootRecordContainsPair A T AC X β L a γ := by
  have hneq : γ.val 0 ≠ γ.val 1 := γ.property.2.1.ne (by decide)
  obtain ⟨h₀,U,hU,hU2⟩ := (H.mem_shortPlanar X 2 L (γ.val 0)).mp (γ.property.1 0)
  have h₁ := ((H.mem_shortPlanar X 2 L (γ.val 1)).mp (γ.property.1 1)).1
  obtain ⟨r,hr,κ,o,hκ,hlen,c,hstar,hK,hcontain⟩ :=
    exists_intersecting_waist_star_cut A T AC Cuts X (γ.val 0) (γ.val 1)
      hneq γ.property.2.2 L h₀ h₁ hg
  let R := Cuts.cut o X κ hκ
  have hcontain' (i : Fin 2) :
      (B).curves.trace (A.primitiveEquiv g n X (γ.val i)) ⊆
        (R.piece c).point '' intrinsicInterior (R.piece c).model := by
    apply hcontain
    fin_cases i <;> simp
  have hcomplexity := actual_cut_component_complexity_ge_two_of_pants_waist A T AC Cuts BG
    X (by omega) hκ c (γ.val 0) U hU2 hU (hcontain' 0)
  have hE2 : 2 ≤ (R.piece c).model.negativeEuler := by
    rwa [cutComponent_negativeEuler_eq_complexity]
  obtain ⟨a,ha⟩ := actual_star_cut_native_root A T AC Cuts X β hr κ o hκ hlen c hstar hE2 hK
  exact ⟨a,fun i => ha ▸ hcontain' i⟩


include Cuts in
/-- The genuine bounded carrier record has uniformly bounded fibers. The
images of the two waists lift into the one recorded intrinsic component,
so Lemma I.2 bounds the number of ordered pairs per cut independently of
the ambient genus, number of cusps, and the representative of the cut. -/
theorem actual_intersecting_pants_bounded_multiplicity
    (BG : ∀ (B₀ : BorderedGeometry.{u,w}) (R : BoundaryRealization B₀),
      (intrinsicInterior B₀).Nonempty → PrimitiveBoundaryClassics B₀ R ∧
        Nonempty (BorderedLoopStraighteningClassics B₀ R) ∧
        Nonempty (BorderedPeripheralClassics B₀ R))
    (L : ℝ) (hg : Nat.ceil (2 * L / Real.pi) + 3 ≤ g) :
    ∃ f : IntersectingPantsPair T X L → IntersectingPantsRootRecord B hc β L,
      ∀ a : IntersectingPantsRootRecord B hc β L,
        Nat.card {γ // f γ = a} ≤
          (primitiveCountBound (4 * Real.pi * (2 * L / Real.pi)) L) ^ 2 := by
  choose record hrecord using fun γ => exists_actual_intersecting_pants_root_record A T AC Cuts X β BG L hg γ
  refine ⟨record, fun a => ?_⟩
  let Q := piece B hc l β a.window a.vertex
  have hK : (Nat.cast Q.model.negativeEuler : ℝ) ≤ 2 * L / Real.pi := a.complexity_upper
  have hex (γ : {γ // record γ = a}) (i : Fin 2) :
      ∃ b : ↥(Q.model.curves.short L), Q.primitiveProjection b.val =
        A.primitiveEquiv g n X (γ.val.val i) := by
    have ht := hrecord γ.val
    unfold rootRecordContainsPair at ht
    rw [γ.property] at ht
    obtain ⟨b,hb⟩ := Q.lift_interior (A.primitiveEquiv g n X (γ.val.val i)) (ht i)
    have hlen : Q.model.curves.length b = H.length (γ.val.val i) := by
      rw [←Q.length_preserved b,hb,A.length_eq]
    have hshort := ((H.mem_shortPlanar X 2 L (γ.val.val i)).mp (γ.val.property.1 i)).1
    have hbshort : Q.model.curves.length b ≤ L := hlen.trans_le hshort
    exact ⟨⟨b,(Q.model.curves.mem_short L b).mpr hbshort⟩,hb⟩
  choose lift hlift using hex
  have hi : Function.Injective lift := by
    intro p q he
    apply Subtype.ext
    apply Subtype.ext
    funext i
    apply (A.primitiveEquiv g n X).injective
    rw [←hlift p i, ←hlift q i, he]
  have hcard := Nat.card_le_card_of_injective lift hi
  have hpool := intrinsic_short_card_le (2 * L / Real.pi) L Q.model Q.double hK
  refine hcard.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
  exact Nat.pow_le_pow_left hpool 2

end WP.V5.Stage1.FixedEnergy
