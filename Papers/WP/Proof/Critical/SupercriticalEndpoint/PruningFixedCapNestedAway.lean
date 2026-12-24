import Papers.WP.Proof.Critical.SupercriticalEndpoint.PruningRegions
import Papers.WP.Proof.Local.BorderedSource.NativeNestedCapAway
import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGraph

/-! The physical nested side in the original cut tree is the literal
shore away from the inherited cuff of the actual bordered cap. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5100000
open Set Topology
open scoped UpperHalfPlane Classical

namespace WP.V5.Stage1.PruningAttachment

open WP WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.V5.EndpointCuts
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.BorderedSource
open WP.RandomGeometry.PlanarCut

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin r → H.Primitive g n X) (ho : T.orbitMem o X κ)

local notation "B" => A.model g n X
local notation "D" => T.cut o
local notation "R" => Cuts.cut o X κ ho

/-- A nested fine branch avoids the entire outer inherited waist. -/
theorem nested_physical_branch_avoids_outer_trace
    (i j : Fin r) (hij : i ≠ j)
    (U V : Finset (Fin (D).components)) (hU : (D).IsSide i U) (hV : (D).IsSide j V)
    (hVU : V ⊆ U) :
    pruningBlock R V ⊆ (pruningTrace A κ i)ᶜ := by
  have hNo (s : Fin 2) : (D).edgeVertex (i,s) ∉ V := by
    have he := side_mem_iff_of_ne (D) j i V hV hij
    have hCross := side_crossing (D) i U hU
    have hBoth : ¬ ((D).edgeVertex (i,0) ∈ U ∧ (D).edgeVertex (i,1) ∈ U) := by
      unfold Xor at hCross
      tauto
    fin_cases s
    · intro h
      exact hBoth ⟨hVU h,hVU (he.mp h)⟩
    · intro h
      exact hBoth ⟨hVU (he.mpr h),hVU h⟩
  intro x hx ht
  rcases (mem_pruningBlock (ho := ho) AC Cuts).mp hx with ⟨a,ha,hx⟩ | ⟨e,s,hs,hx⟩
  · rw [pruningPieceInterior,(R).image_eq] at hx
    exact hx.choose i ht
  · by_cases h : e = i
    · subst e
      exact hNo s hs
    · have hD := (AC.disjoint_iff g n X (κ e) (κ i) ((T.orbit_injective o X κ ho).ne h)).mp
        (T.orbit_disjoint o X κ ho e i h)
      exact Set.disjoint_left.mp hD hx ht

/-- A nested inner branch of the original cut graph gives exactly the
literal connected shore in the fixed positive bordered cap. The
embedding, inner geodesic and inherited cuff are all compared on the
one original ambient surface. -/
theorem native_cap_away_side_eq_nested_original_pruning_block
    (i j : Fin r) (hij : i ≠ j)
    (U V : Finset (Fin (D).components)) (hU : (D).IsSide i U) (hV : (D).IsSide j V)
    (hVU : V ⊆ U)
    (o' : T.Orbit g n 1) (ho' : T.orbitMem o' X (fun _ => κ j))
    {Bcap : BorderedGeometry.{u,w}} {Γ : SurfaceGroup}
    (l : SL2Lift (Deck Γ)) (C : CoreCoordinateRealization Bcap.surface Γ)
    (γ : Bcap.curves.Primitive) (hs : SimpleTrace Bcap γ)
    (f : Bcap.surface.Point → (B).surface.Point) (hf : IsEmbedding f)
    (hRange : range f = pruningBlock R U)
    (hTrace : f ⁻¹' pruningTrace A κ j = Bcap.curves.trace γ)
    (q : Bcap.surface.Point) (hRoot : f q ∈ pruningTrace A κ i) :
    (Bcap.curves.trace γ)ᶜ \ connectedComponentIn (Bcap.curves.trace γ)ᶜ q =
      f ⁻¹' (pruningBlock R V \ pruningTrace A κ j) := by
  let R' := Cuts.cut o' X (fun _ : Fin 1 => κ j) ho'
  let Tj := pruningTrace A κ j
  let Vj := pruningBlock R V \ Tj
  have hAvoid := nested_physical_branch_avoids_outer_trace A T AC Cuts o X κ ho i j hij
    U V hU hV hVU
  have hRootOut : f q ∉ Vj := fun h => hAvoid h.1 hRoot
  have hSub : Vj ⊆ range f := by
    rw [hRange]
    exact sdiff_subset.trans (pruningBlock_mono R hVU)
  have hTw := (AC.disjoint_iff g n X (κ i) (κ j) ((T.orbit_injective o X κ ho).ne hij)).mp
    (T.orbit_disjoint o X κ ho i j hij)
  have hq : f q ∉ Tj := fun h => Set.disjoint_left.mp hTw hRoot h
  obtain ⟨c,hc,_⟩ := pruningBlock_side_eq_single_cut_piece (ho := ho) AC Cuts j hV o' ho'
  let S := cutComplement A (fun _ : Fin 1 => κ j)
  have hS : S = Tjᶜ := by
    ext x
    constructor
    · intro hx
      exact hx 0
    · intro hx _
      exact hx
  obtain ⟨y,hy⟩ := ConnectedComponents.surjective_coe ((R').componentEquiv.symm c)
  have hVj : Vj = connectedComponentIn S y.val := by
    change pruningBlock R V \ pruningTrace A κ j = _
    rw [hc,pruningPieceInterior,(R').image_eq,connectedComponentIn_eq_image y.property]
    ext x
    constructor
    · rintro ⟨hx,hL⟩
      refine ⟨⟨x,hx⟩,ConnectedComponents.coe_eq_coe'.mp ?_,rfl⟩
      have hcy : (R').componentEquiv (ConnectedComponents.mk y) = c :=
        (congrArg (R').componentEquiv hy).trans ((R').componentEquiv.apply_symm_apply c)
      exact (R').componentEquiv.injective (hL.trans hcy.symm)
    · rintro ⟨p,hp,rfl⟩
      refine ⟨p.property,?_⟩
      have hc' := (ConnectedComponents.coe_eq_coe'.mpr hp).trans hy
      exact (congrArg (R').componentEquiv hc').trans ((R').componentEquiv.apply_symm_apply c)
  rw [hS] at hVj
  have hy' : y.val ∉ Tj := by
    have hY : y.val ∈ S := y.property
    rwa [hS] at hY
  change _ = f ⁻¹' Vj
  rw [hVj]
  exact native_nested_shore_eq_away_from_cap_root l C γ hs f hf Tj hTrace q hq y.val hy'
    (hVj ▸ hRootOut) (hVj ▸ hSub)

end WP.V5.Stage1.PruningAttachment
