import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgePreservedPhysicalCore
import Papers.WP.Proof.Geometry.ActualPantsLeafNeighborhood.MovingEdgeJointFailureCut

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0

universe u v w uT

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.CoreSL WP.V5.PreassignedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.SourceLoops WP.Critical.ShortConfiguration
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open scoped UpperHalfPlane MatrixGroups Classical BigOperators

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,uT} G H)
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  (RG : MulticurveRestrictionGeometry G H T)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)
  (l : SL2Lift (sourceDeck (A.model g n X).surface))

local notation "B" => A.model g n X
local notation "hc" => AC.complete_domain g n X
local notation "O" => physicalCut A X κ
local notation "CY" => WP.Topology.FiniteCyclicInterval.classics

local instance closeCompetitorWitnessDiscrete : DiscreteTopology l.group := source_lift_discrete (B).surface l
local instance closeCompetitorWitnessFree : IsCancelSMul l.group ℍ := source_lift_free (B).surface l

include RG in
/-- The closest physical arc is read in the actual cut containing the
competing pants. Its endpoint records whether it first hit an old waist
or reached that specific competitor. -/
theorem moving_edge_close_disjoint_competitor_exterior_arc
    (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U) (hU : U.card = 2)
    (hne : ∀ i, β ≠ κ i)
    (hDis : ∀ i, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ i)))
      ((B).curves.trace (A.primitiveEquiv g n X β)))
    (oβ : T.Orbit g n 1) (hβMem : T.orbitMem oβ X (fun _ : Fin 1 => β))
    (bLeaf : Fin 1 → Fin (T.cut oβ).components)
    (hbLeaf : ∀ i, PantsLeafData (T.cut oβ) i (bLeaf i))
    (i : Fin k) (R : ℝ)
    (hNear : ∃ x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∃ y ∈ range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point, dist x y < R) :
    let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
    let ι : Fin k ↪ Fin (k+1) := ⟨Fin.castSucc,Fin.castSucc_injective k⟩
    let F := cutClasses (B).surface hc (B).curves l (physicalCut A X ρ)
    ∃ (p : T.Orbit g n (k+1)) (hp : T.orbitMem p X ρ) (_Pread : (T.cut p).Gluing ι (T.cut o))
      (pLeaf : Fin (k+1) → Fin (T.cut p).components) (w : Fin (k+1) → ℍ),
      (∀ j, PantsLeafData (T.cut p) j (pLeaf j)) ∧
      (T.cut p).cuspSet {pLeaf (Fin.last k)} = U ∧
      (∀ j, w j ∈ cutOpen l.group F) ∧
      (∀ j, sourceImage B hc l F (w j) = ((Cuts.cut p X ρ hp).piece (pLeaf j)).point ''
        intrinsicInterior ((Cuts.cut p X ρ hp).piece (pLeaf j)).model) ∧
      (∀ e : Fin k, range ((Cuts.cut p X ρ hp).piece (pLeaf e.castSucc)).point =
        range ((Cuts.cut o X κ hκ).piece (leaf e)).point) ∧
      ∃ (d : Fin (k+1)) (a : ℝ → ℍ) (ℓ : ℝ), 0 < ℓ ∧ ℓ < R ∧ Isometry a ∧
        (B).surface.project (a 0) ∈ (B).curves.trace (A.primitiveEquiv g n X (ρ i.castSucc)) ∧
        (B).surface.project (a ℓ) ∈ (B).curves.trace (A.primitiveEquiv g n X (ρ d)) ∧
        InjOn ((B).surface.project ∘ a) (Icc 0 ℓ) ∧
        (∀ t ∈ Ioo 0 ℓ, ∀ j, (B).surface.project (a t) ∉ range ((Cuts.cut p X ρ hp).piece (pLeaf j)).point) := by
  let : DiscreteTopology l.group := source_lift_discrete (B).surface l
  let : IsCancelSMul l.group ℍ := source_lift_free (B).surface l
  let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
  have hOld (e : Fin k) : ρ e.castSucc = κ e := by simp only [ρ,Fin.snoc_castSucc]
  have hLast : ρ (Fin.last k) = β := by simp only [ρ,Fin.snoc_last]
  have hIndex (e : Fin k) : e.castSucc ≠ Fin.last k := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_last] at hval
    have := e.isLt
    omega
  obtain ⟨p,hp,Pread,pLeaf,hPLeaf,_,hNewCusp,w,hw,hYw⟩ :=
    moving_edge_extend_cut_by_disjoint_competitor A T AC Cuts RG o X κ hκ l
      hg leaf hleaf β U hβ hU hne hDis
  have oldCore (e : Fin k) :
      range ((Cuts.cut p X ρ hp).piece (pLeaf e.castSucc)).point =
        range ((Cuts.cut o X κ hκ).piece (leaf e)).point :=
    (moving_edge_marked_leaf_physical_core_eq_after_refinement A T AC Cuts o p X κ hκ ρ hp
      hg Fin.castSucc hOld leaf hleaf pLeaf hPLeaf e).2
  have newCore : range ((Cuts.cut p X ρ hp).piece (pLeaf (Fin.last k))).point =
      range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point :=
    (moving_edge_marked_leaf_physical_core_eq_after_refinement A T AC Cuts oβ p X
      (fun _ : Fin 1 => β) hβMem ρ hp hg (fun _ => Fin.last k) (fun _ => hLast)
        bLeaf hbLeaf pLeaf hPLeaf 0).2
  have hNear' : ∃ x ∈ range ((Cuts.cut p X ρ hp).piece (pLeaf i.castSucc)).point,
      ∃ y ∈ range ((Cuts.cut p X ρ hp).piece (pLeaf (Fin.last k))).point, dist x y < R := by
    rwa [oldCore i, newCore]
  obtain ⟨d,a,ℓ,hℓ,hShort,ha,hStart,hEnd,hInj,_,hAvoid⟩ :=
    moving_edge_close_physical_pants_exterior_arc A T AC Cuts p X ρ hp l
      pLeaf hPLeaf w hw hYw i.castSucc (Fin.last k) (hIndex i) R hNear'
  exact ⟨p,hp,Pread,pLeaf,w,hPLeaf,hNewCusp,hw,hYw,oldCore,d,a,ℓ,hℓ,hShort,ha,hStart,hEnd,hInj,hAvoid⟩

include RG l in
/-- A close, disjoint competitor produces a single actual augmentation
of the original cut with at most two new curves. If the shortest
exterior arc first hits another old waist, only the original marking is
cut. If it reaches the competing pants, the competitor and at most one
connecting cuff are added. -/
theorem moving_edge_close_disjoint_competitor_physical_witness
    (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U) (hU : U.card = 2)
    (hne : ∀ i, β ≠ κ i)
    (hDis : ∀ i, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ i)))
      ((B).curves.trace (A.primitiveEquiv g n X β)))
    (oβ : T.Orbit g n 1) (hβMem : T.orbitMem oβ X (fun _ : Fin 1 => β))
    (bLeaf : Fin 1 → Fin (T.cut oβ).components)
    (hbLeaf : ∀ i, PantsLeafData (T.cut oβ) i (bLeaf i))
    (i : Fin k) (R : ℝ)
    (hNear : ∃ x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∃ y ∈ range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point, dist x y < R) :
    let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
    ∃ (d : Fin (k+1)) (ℓ : ℝ), 0 < ℓ ∧ ℓ < R ∧
      ∃ S : Finset (B).curves.Primitive,
        O ⊆ S ∧ (S \ O).card ≤ 2 ∧
        (∑ a ∈ S \ O,(B).curves.length a) ≤
          (if i.castSucc = d then H.length (κ i) else H.length (κ i) + H.length (ρ d)) +
            2*ℓ + (if d = Fin.last k then H.length β else 0) ∧
        (∀ a ∈ S, SimpleTrace B a) ∧
        (∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint ((B).curves.trace a) ((B).curves.trace b)) ∧
        (d = Fin.last k → A.primitiveEquiv g n X β ∈ S \ O) := by
  let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
  have hOld (e : Fin k) : ρ e.castSucc = κ e := by simp only [ρ,Fin.snoc_castSucc]
  have hLast : ρ (Fin.last k) = β := by simp only [ρ,Fin.snoc_last]
  have hIndex (e : Fin k) : e.castSucc ≠ Fin.last k := by
    intro h
    have hval := congrArg Fin.val h
    simp only [Fin.val_castSucc,Fin.val_last] at hval
    have := e.isLt
    omega
  obtain ⟨p,hp,_,pLeaf,w,hPLeaf,_,hw,hYw,oldCore,d,a,ℓ,hℓ,hShort,ha,hStart,hEnd,hInj,hAvoid⟩ :=
    moving_edge_close_disjoint_competitor_exterior_arc A T AC Cuts RG o X κ hκ l
      hg leaf hleaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R hNear
  refine ⟨d,ℓ,hℓ,hShort,?_⟩
  revert hEnd
  refine Fin.lastCases ?_ (fun d => ?_) d
  · intro hEnd
    obtain ⟨_,N,D,_,_,_,hCard,hLen,hS,hD⟩ :=
      moving_edge_actual_exterior_arc_augmented_cut A T AC Cuts p X ρ hp l
        pLeaf hPLeaf w hw hYw i.castSucc (Fin.last k) a ℓ hℓ ha hStart hEnd hInj hAvoid
    let b := A.primitiveEquiv g n X β
    let D₀ := physicalCut A X ρ
    let W := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l) \ D₀
    let S := D₀ ∪ W
    have hD₀ : D₀ = insert b O := by
      ext x
      simp only [D₀,physicalCut,Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨j,rfl⟩
        refine Fin.lastCases ?_ (fun e => ?_) j
        · exact Or.inl (congrArg (A.primitiveEquiv g n X) hLast)
        · exact Or.inr ⟨e,(congrArg (A.primitiveEquiv g n X) (hOld e)).symm⟩
      · rintro (rfl | ⟨j,rfl⟩)
        · exact ⟨Fin.last k,congrArg (A.primitiveEquiv g n X) hLast⟩
        · exact ⟨j.castSucc,congrArg (A.primitiveEquiv g n X) (hOld j)⟩
    have hbO : b ∉ O := by
      intro hh
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hh
      exact hne j ((A.primitiveEquiv g n X).injective hj.symm)
    have hOD : O ⊆ D₀ := by
      rw [hD₀]
      exact Finset.subset_insert _ _
    have hW (x : (B).curves.Primitive) (hx : x ∈ W) : x ∉ O :=
      fun h => (Finset.mem_sdiff.mp hx).2 (hOD h)
    have hbW : b ∉ W := by
      intro h
      exact (Finset.mem_sdiff.mp h).2 (hD₀.symm ▸ Finset.mem_insert_self _ _)
    have hDiff : S \ O = insert b W := by
      ext x
      simp only [S,hD₀,Finset.mem_sdiff,Finset.mem_union,Finset.mem_insert]
      constructor
      · rintro ⟨(h | h) | h,hn⟩
        · exact Or.inl h
        · exact False.elim (hn h)
        · exact Or.inr h
      · rintro (rfl | h)
        · exact ⟨Or.inl (Or.inl rfl),hbO⟩
        · exact ⟨Or.inr h,hW x h⟩
    refine ⟨S,fun x hx => Finset.mem_union.mpr (Or.inl (hOD hx)),?_,?_,hS,hD,?_⟩
    · rw [hDiff,Finset.card_insert_of_notMem hbW]
      have h : W.card ≤ 1 := by simpa only [W,D₀,ite_eq_right (hIndex i)] using hCard
      omega
    · rw [hDiff,Finset.sum_insert hbW,ite_eq_right (hIndex i),ite_eq_left rfl]
      have h := hLen
      rw [ite_eq_right (hIndex i),hOld,hLast] at h
      simp only [Fin.snoc_last,b,A.length_eq g n X β]
      have hWLength : (∑ f ∈ W, (B).curves.length f) ≤ H.length (κ i) + H.length β + 2 * ℓ := h
      linarith only [hWLength]
    · intro _
      rw [hDiff]
      exact Finset.mem_insert_self _ _
  · intro hEnd
    have hsrc (e : Fin k) :=
      exists_original_component_native_image A T AC o X κ hκ l (Cuts.cut o X κ hκ) (leaf e)
    choose z hz hY using hsrc
    have hAvoid' : ∀ t ∈ Ioo 0 ℓ, ∀ e,
        (B).surface.project (a t) ∉ range ((Cuts.cut o X κ hκ).piece (leaf e)).point := by
      intro t ht e
      rw [← oldCore e]
      exact hAvoid t ht e.castSucc
    simp only [Fin.snoc_castSucc] at hStart hEnd
    obtain ⟨_,N,D,_,_,_,hCard,hLen,hS,hD⟩ :=
      moving_edge_actual_exterior_arc_augmented_cut A T AC Cuts o X κ hκ l
        leaf hleaf z hz hY i d a ℓ hℓ ha hStart hEnd hInj hAvoid'
    let W := essentialGeodesics B N D CY hc (sourceLoopStraightening B hc l) \ O
    let S := O ∪ W
    have hDiff : S \ O = W := by
      ext a
      simp only [S,W,Finset.mem_sdiff,Finset.mem_union]
      tauto
    have hEq : i.castSucc = d.castSucc ↔ i = d := (Fin.castSucc_injective k).eq_iff
    refine ⟨S,Finset.subset_union_left,?_,?_,hS,hD,fun h => False.elim (hIndex d h)⟩
    · rw [hDiff]
      have h : W.card ≤ if i = d then 2 else 1 := hCard
      split_ifs at h <;> omega
    · rw [hDiff]
      simpa only [hEq,Fin.snoc_castSucc,ite_eq_right (hIndex d),add_zero] using hLen

include RG l in
/-- The original WP orbit of the close-disjoint witness retains every old
ordered slot. When the arc reaches the competitor, its actual waist is
one of the new slots, with its original labels and length. -/
theorem moving_edge_close_disjoint_competitor_marked_witness
    (hg : 1 ≤ g)
    (leaf : Fin k → Fin (T.cut o).components) (hleaf : ∀ i, PantsLeafData (T.cut o) i (leaf i))
    (β : H.Primitive g n X) (U : Finset (Fin n)) (hβ : H.planarSide β = some U) (hU : U.card = 2)
    (hne : ∀ i, β ≠ κ i)
    (hDis : ∀ i, Disjoint ((B).curves.trace (A.primitiveEquiv g n X (κ i)))
      ((B).curves.trace (A.primitiveEquiv g n X β)))
    (oβ : T.Orbit g n 1) (hβMem : T.orbitMem oβ X (fun _ : Fin 1 => β))
    (bLeaf : Fin 1 → Fin (T.cut oβ).components)
    (hbLeaf : ∀ i, PantsLeafData (T.cut oβ) i (bLeaf i))
    (i : Fin k) (R : ℝ)
    (hNear : ∃ x ∈ range ((Cuts.cut o X κ hκ).piece (leaf i)).point,
      ∃ y ∈ range ((Cuts.cut oβ X (fun _ : Fin 1 => β) hβMem).piece (bLeaf 0)).point, dist x y < R) :
    let ρ : Fin (k+1) → H.Primitive g n X := Fin.snoc κ β
    ∃ (d : Fin (k+1)) (ℓ : ℝ) (m : ℕ), 0 < ℓ ∧ ℓ < R ∧ m ≤ 2 ∧
      ∃ (q : T.Orbit g n (k+m)) (ι : Fin k ↪ Fin (k+m)) (τ : Fin (k+m) → H.Primitive g n X),
        T.orbitMem q X τ ∧ (∀ e, τ (ι e) = κ e) ∧ Nonempty ((T.cut q).Gluing ι (T.cut o)) ∧
        (∑ e ∈ Finset.univ.filter (· ∉ range ι), H.length (τ e)) ≤
          (if i.castSucc = d then H.length (κ i) else H.length (κ i) + H.length (ρ d)) +
            2*ℓ + (if d = Fin.last k then H.length β else 0) ∧
        (d = Fin.last k → ∃ e ∉ range ι, τ e = β) := by
  obtain ⟨d,ℓ,hℓ,hShort,S,hOld,hCard,hLen,hS,hD,hβS⟩ :=
    moving_edge_close_disjoint_competitor_physical_witness A T AC Cuts RG o X κ hκ l
      hg leaf hleaf β U hβ hU hne hDis oβ hβMem bLeaf hbLeaf i R hNear
  obtain ⟨q,ι,τ,hq,hRead,hGlue,hLength,hSlots⟩ :=
    moving_edge_actual_augmented_cut_ordered_new_slots A T AC RG o X κ hκ S hOld hS hD
  refine ⟨d,ℓ,(S \ O).card,hℓ,hShort,hCard,q,ι,τ,hq,hRead,hGlue,hLength.trans_le hLen,?_⟩
  intro hd
  obtain ⟨e,he,hExact⟩ := (hSlots _).mp (hβS hd)
  exact ⟨e,he,(A.primitiveEquiv g n X).injective hExact⟩

end WP.V5.Stage1.LeafNeighborhood
