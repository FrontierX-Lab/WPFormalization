import Papers.WP.Proof.External.ArbitraryQuotientEssentialAnnulus
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicCutExteriorPaths

/-! A protected primitive contour in a different class stays off a
compact embedded part of the actual cyclic surface. -/

noncomputable section
set_option autoImplicit false

open Function Set Topology
open scoped MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel WP.External.ShortLoopStraighteningGeometry
open WP.Topology.ActualEssentialAnnulus

namespace WP.Spectral.RelativeGeodesic

/-- Transporting a primitive original endpoint into this cyclic subgroup
would put it in the old unoriented conjugacy class. -/
theorem different_original_primitive_class_avoids_cyclic_deck
    (Γ : Subgroup SL(2,ℝ)) (γ δ : Γ)
    (hPrimitive : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hDifferent : ¬ ∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹) (d : Γ) :
    ((d⁻¹*δ*d : Γ) : SL(2,ℝ)) ∉ Subgroup.zpowers (γ : SL(2,ℝ)) := by
  intro hMem
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hMem
  have he : d⁻¹*δ*d=γ^n := Subtype.ext (by simpa only [Subgroup.coe_zpow] using hn.symm)
  let η : Γ := d⁻¹*δ*d
  have hPrimη (a : Γ) (m : ℕ) (hm : 2 ≤ m) (heq : a^m=η) : False := by
    apply hPrimitive (d*a*d⁻¹) m hm
    calc
      (d*a*d⁻¹)^m = d*a^m*d⁻¹ := conj_pow
      _ = δ := by rw [heq]; dsimp [η]; group
  apply hDifferent
  rcases FreeLoops.eq_or_inv_of_primitive_zpow γ η hPrimη n he with h | h
  · exact ⟨d,Or.inl (by rw [←h]; dsimp [η]; group)⟩
  · exact ⟨d,Or.inr (by rw [←h]; dsimp [η]; group)⟩

/-- Projection of a compact cyclic carrier can only have frontier
points coming from the physical frontier of the old carrier. -/
theorem cyclic_projection_frontier_subset
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))))) (hA : IsCompact A) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    frontier (p '' A) ⊆ p '' frontier A := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  have hOpen : IsOpenMap p := cyclic_projection_isOpenMap Γ γ
  have hClosed : IsClosed (p '' A) := (hA.image p.continuous).isClosed
  dsimp only
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hClosed.frontier_subset hx
  refine ⟨y, ⟨subset_closure hy, ?_⟩, rfl⟩
  intro hInside
  exact hx.2 ((interior_maximal (image_mono interior_subset) (hOpen _ isOpen_interior))
    (mem_image_of_mem p hInside))

/-- When an original boundary-disjoint contour enters the compact
projected carrier, its literal whole lift translates into that same
cyclic carrier and the transported deck belongs to its cyclic subgroup. -/
theorem exists_translated_original_lift_in_actual_cyclic_carrier
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ δ : Γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2,ℝ))))) (hA : IsCompact A)
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hEnd : F 1 = (δ : SL(2,ℝ)) • F 0) :
    let K := Subgroup.zpowers (γ : SL(2,ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    InjOn p A → Disjoint f.trace (p '' frontier A) → (f.trace ∩ p '' A).Nonempty →
      ∃ d : Γ, ((d⁻¹ * δ * d : Γ) : SL(2,ℝ)) ∈ K ∧
        ∀ t : unitInterval, OrbitSurface.projection K ((d⁻¹ : Γ) • F t) ∈ A := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  have hK : K ≤ Γ := Subgroup.zpowers_le.mpr γ.property
  let p := SubgroupLoops.inclusion K Γ hK
  let B := p '' A
  have hB : IsClosed B := (hA.image p.continuous).isClosed
  dsimp only
  intro hInj hFront hMeet
  have hFrontier := cyclic_projection_frontier_subset Γ γ A hA
  have hSep : Disjoint f.trace (frontier B) := hFront.mono_right hFrontier
  obtain ⟨x,hx,hxB⟩ := hMeet
  have hCover : f.trace ⊆ interior B ∪ Bᶜ := by
    intro y hy
    by_cases h : y ∈ B
    · left
      by_contra hn
      exact disjoint_left.mp hSep hy ⟨subset_closure h, hn⟩
    · exact Or.inr h
  have hInside := ((isPreconnected_range f.map.continuous).subset_or_subset isOpen_interior
    hB.isOpen_compl ((disjoint_compl_right : Disjoint B Bᶜ).mono_left interior_subset) hCover).resolve_right
    (fun h => h hx hxB)
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let pA (y : A) := p y.val
  have hpA : Continuous pA := p.continuous.comp continuous_subtype_val
  have hpInj : Injective pA := fun y w h => Subtype.ext (hInj y.property w.property h)
  let e := (hpA.isClosedEmbedding hpInj).isEmbedding.toHomeomorph
  have hR (t : unitInterval) : f.map t ∈ range pA := by
    obtain ⟨y, hy, he⟩ := interior_subset (hInside (mem_range_self t))
    exact ⟨⟨y, hy⟩, he⟩
  let g : ClosedLoop (OrbitSurface K) := ⟨⟨fun t => (e.symm ⟨f.map t, hR t⟩).val,
    continuous_subtype_val.comp (e.symm.continuous.comp (f.map.continuous.subtype_mk _))⟩,
    congrArg (fun u : range pA => (e.symm u).val) (Subtype.ext f.closed)⟩
  have hLift (t : unitInterval) : p (g.map t) = f.map t := congrArg Subtype.val (e.apply_symm_apply _)
  let : DiscreteTopology K := SubgroupLoops.discrete_of_le K Γ hK
  let : IsCancelSMul K ℍ := SubgroupLoops.free_of_le K Γ hK
  obtain ⟨G, η, hG, hη⟩ := FreeLoops.exists_deck_lift K g
  have hGΓ (t : unitInterval) : OrbitSurface.projection Γ (G t) = f.map t := by
    have he : OrbitSurface.projection K (G t) = g.map t := congrFun hG t
    exact (SubgroupLoops.inclusion_projection K Γ hK (G t)).symm.trans
      ((congrArg p he).trans (hLift t))
  obtain ⟨d, hd⟩ := (OrbitSurface.projection_eq_iff Γ (G 0) (F 0)).mp
    ((hGΓ 0).trans (congrFun hF 0).symm)
  have hAlign : (F : unitInterval → ℍ) = fun t => (d : SL(2, ℝ)) • G t := by
    apply (OrbitSurface.projection_isCoveringMap Γ).eq_of_comp_eq F.continuous
      ((continuous_const_smul (d : SL(2, ℝ))).comp G.continuous) _ 0 hd.symm
    funext t
    change OrbitSurface.projection Γ (F t) = OrbitSurface.projection Γ ((d : SL(2, ℝ)) • G t)
    exact (congrFun hF t).trans
      ((hGΓ t).symm.trans ((OrbitSurface.projection_smul Γ d (G t)).symm))
  let ηΓ : Γ := ⟨η, hK η.property⟩
  have hConj : d⁻¹ * δ * d = ηΓ := by
    apply IsCancelSMul.right_cancel _ _ (G 0)
    change ((d⁻¹ * δ * d : Γ) : SL(2, ℝ)) • G 0 = (η : SL(2, ℝ)) • G 0
    rw [Subgroup.coe_mul, Subgroup.coe_mul, mul_smul, mul_smul, ← congrFun hAlign 0, ← hEnd,
      congrFun hAlign 1, Subgroup.coe_inv, inv_smul_smul, hη]
  refine ⟨d,hConj.symm ▸ η.property,fun t => ?_⟩
  change OrbitSurface.projection K ((d⁻¹ : SL(2,ℝ)) • F t) ∈ A
  rw [congrFun hAlign t,inv_smul_smul]
  change (OrbitSurface.projection K ∘ G) t ∈ A
  rw [congrFun hG t]
  exact (e.symm ⟨f.map t, hR t⟩).property

/-- A loop in the complement of the boundary of the compact projected
carrier cannot enter it unless its original deck endpoint is conjugate
into the chosen cyclic subgroup. -/
theorem protected_trace_avoids_actual_cyclic_carrier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ δ : Γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))))) (hA : IsCompact A)
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hEnd : F 1 = (δ : SL(2, ℝ)) • F 0)
    (hExclude : ∀ d : Γ, ((d⁻¹ * δ * d : Γ) : SL(2, ℝ)) ∉ Subgroup.zpowers (γ : SL(2, ℝ))) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    InjOn p A → Disjoint f.trace (p '' frontier A) → Disjoint f.trace (p '' A) := by
  dsimp only
  intro hInj hFront
  apply disjoint_left.mpr
  intro x hx hxA
  obtain ⟨d,hD,_⟩ := exists_translated_original_lift_in_actual_cyclic_carrier Γ γ δ A hA
    f F hF hEnd hInj hFront ⟨x,hx,hxA⟩
  exact hExclude d hD

/-- An adjacent protected curve with the same literal primitive deck
avoids the entire carrier if its own cyclic lift avoids that carrier.
The original centralizer rules out a competing sheet of this lift. -/
theorem protected_same_primitive_lift_avoids_actual_cyclic_carrier
    (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ : Γ)
    (δ : Γ) (hSame : δ = γ ∨ δ = γ⁻¹)
    (hγ : γ ≠ 1) (hPrimitive : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2,ℝ))))) (hA : IsCompact A)
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hEnd : F 1 = (δ : SL(2,ℝ)) • F 0) :
    let K := Subgroup.zpowers (γ : SL(2,ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    InjOn p A → Disjoint f.trace (p '' frontier A) →
    Disjoint (range (OrbitSurface.projection K ∘ F)) A → Disjoint f.trace (p '' A) := by
  let K := Subgroup.zpowers (γ : SL(2,ℝ))
  dsimp only
  intro hInj hFront hLiteral
  apply disjoint_left.mpr
  intro x hx hxA
  obtain ⟨d,hD,hAll⟩ := exists_translated_original_lift_in_actual_cyclic_carrier Γ γ δ A hA
    f F hF hEnd hInj hFront ⟨x,hx,hxA⟩
  have hConj : ((d⁻¹ * γ * d : Γ) : SL(2,ℝ)) ∈ K := by
    rcases hSame with h | h
    · simpa only [h] using hD
    · have hInv := K.inv_mem hD
      rw [h] at hInv
      have he : (d⁻¹ * γ⁻¹ * d : Γ)⁻¹ = d⁻¹ * γ * d := by group
      exact (congrArg Subtype.val he) ▸ hInv
  obtain ⟨n,hn⟩ := Subgroup.mem_zpowers_iff.mp hConj
  have he : d⁻¹ * γ ^ (1 : ℕ) * (d⁻¹)⁻¹ = γ ^ n := by
    apply Subtype.ext
    simpa only [pow_one,inv_inv,Subgroup.coe_zpow] using hn.symm
  have hd := primitive_commensurator_mem_zpowers Γ γ d⁻¹ hγ hPrimitive 1 Nat.one_pos n he
  obtain ⟨k,hk⟩ := Subgroup.mem_zpowers_iff.mp hd
  have hdK : ((d⁻¹ : Γ) : SL(2,ℝ)) ∈ K :=
    Subgroup.mem_zpowers_iff.mpr ⟨k,by simpa only [Subgroup.coe_zpow] using congrArg Subtype.val hk⟩
  have hproj : (OrbitSurface.projection K) ((d⁻¹ : Γ) • F 0) = OrbitSurface.projection K (F 0) :=
    OrbitSurface.projection_smul K ⟨_,hdK⟩ (F 0)
  have h0 := hAll 0
  change OrbitSurface.projection K ((d⁻¹ : Γ) • F 0) ∈ A at h0
  rw [hproj] at h0
  exact disjoint_left.mp hLiteral (mem_range_self (0 : unitInterval)) h0

/-- A protected original primitive contour in a different class is
disjoint from the entire projected compact carrier. -/
theorem protected_distinct_class_avoids_actual_cyclic_carrier
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (γ δ : Γ)
    (A : Set (OrbitSurface (Subgroup.zpowers (γ : SL(2, ℝ))))) (hA : IsCompact A)
    (f : ClosedLoop (OrbitSurface Γ)) (F : C(unitInterval, ℍ))
    (hF : OrbitSurface.projection Γ ∘ F = f.map) (hEnd : F 1 = (δ : SL(2, ℝ)) • F 0)
    (hPrimitive : ∀ a : Γ, ∀ m : ℕ, 2 ≤ m → a ^ m ≠ δ)
    (hDifferent : ¬ ∃ c : Γ, δ = c * γ * c⁻¹ ∨ δ = c * γ⁻¹ * c⁻¹) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    InjOn p A → Disjoint f.trace (p '' frontier A) → Disjoint f.trace (p '' A) :=
  protected_trace_avoids_actual_cyclic_carrier Γ γ δ A hA f F hF hEnd
    (different_original_primitive_class_avoids_cyclic_deck Γ γ δ hPrimitive hDifferent)

section Cut

open WP.Geometry.HyperbolicModel.ConvexDomain WP.Geometry.HyperbolicModel.FiniteCut
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge

variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
  (F : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ F)

local notation "Γ" => pieceGroup Δ F z
local notation "C" => pieceDomain Δ F z
local notation "π" => OrbitSurface.projection Γ

include hz in
/-- An actual annulus in the primitive cyclic quotient projects
injectively into the same physical cut, with its literal boundary lifts. -/
theorem exists_cyclic_annulus_carrier_in_cut_of_aligned_lifts
    (f g : ClosedLoop (OrbitSurface Γ)) (hf : f.Simple) (hg : g.Simple)
    (L R : C(unitInterval, ℍ)) (γ : Γ) (hγ : γ ≠ 1)
    (hL : π ∘ L = f.map) (hR : π ∘ R = g.map)
    (hLEnd : L 1 = (γ : SL(2, ℝ)) • L 0) (hREnd : R 1 = (γ : SL(2, ℝ)) • R 0)
    (hfInside : f.trace ⊆ interior (imageDomain Γ C))
    (hgInside : g.trace ⊆ interior (imageDomain Γ C)) (hDisj : Disjoint f.trace g.trace) :
    let K := Subgroup.zpowers (γ : SL(2, ℝ))
    let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
    ∃ A : AnnulusBetween (cyclicLoop Γ γ L hLEnd) (cyclicLoop Γ γ R hREnd),
      frontier (range A.map) = (cyclicLoop Γ γ L hLEnd).trace ∪ (cyclicLoop Γ γ R hREnd).trace ∧
      InjOn p (range A.map) ∧ p '' range A.map ⊆ interior (imageDomain Γ C) := by
  let K := Subgroup.zpowers (γ : SL(2, ℝ))
  let p := SubgroupLoops.inclusion K Γ (Subgroup.zpowers_le.mpr γ.property)
  obtain ⟨A, hA, hInj⟩ := exists_cyclic_annulus_carrier_of_aligned_lifts Γ f g hf hg L R γ hγ
    hL hR hLEnd hREnd hDisj
  have hCompact : IsCompact (range A.map) := isCompact_range A.map.continuous
  have hFront := cyclic_projection_frontier_subset Γ γ (range A.map) hCompact
  change frontier (p '' range A.map) ⊆ p '' frontier (range A.map) at hFront
  rw [hA, image_union, cyclicLoop_trace_project Γ γ f L hL hLEnd,
    cyclicLoop_trace_project Γ γ g R hR hREnd] at hFront
  exact ⟨A, hA, hInj, compact_carrier_subset_cut_interior Δ F z hz _
    (hCompact.image p.continuous) (hFront.trans (union_subset hfInside hgInside))⟩

end Cut

end WP.Spectral.RelativeGeodesic
