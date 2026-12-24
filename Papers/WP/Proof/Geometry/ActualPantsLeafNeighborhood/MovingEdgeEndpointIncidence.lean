import Papers.WP.Proof.Critical.ShortConfigurationRecordingComponents
import Papers.WP.Proof.External.ShortActualCutRealizationGeometry

/-! Physical approach to an original cut cuff determines an actual graph
half-side, on the one true piece containing the approaching path. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
universe u v w z

namespace WP.V5.Stage1.LeafNeighborhood

open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry WP.Critical.ShortConfiguration

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}
  (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
  (AC : AmbientCurveCompatibility A T)
  (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {g n k : ℕ} (o : T.Orbit g n k) (X : G.Moduli g n (fun _ => 0))
  (κ : Fin k → H.Primitive g n X) (hκ : T.orbitMem o X κ)

local notation "B" => A.model g n X
local notation "Q" => Cuts.cut o X κ hκ
local notation "U" c:max => ((Q).piece c).point '' intrinsicInterior ((Q).piece c).model
local notation "C" e:max => (B).curves.trace (A.primitiveEquiv g n X (κ e))

/-- Every contact of a connected original open-cut subset with the true
cut traces has the correct edge label on its unique `T.cut` component. -/
theorem moving_edge_contact_actual_half_side
    (S : Set (B).surface.Point) (hS : S.Nonempty)
    (hConn : IsPreconnected S) (hCut : S ⊆ cutComplement A κ) :
    ∃! c : Fin (T.cut o).components, S ⊆ U c ∧
      ∀ e : Fin k, (closure S ∩ C e).Nonempty →
        ∃ b : Fin 2, (T.cut o).edgeVertex (e,b) = c := by
  obtain ⟨c,hSc,hUniq⟩ := cut_realization_unique_piece Q S hS hConn hCut
  refine ⟨c,⟨hSc,?_⟩,fun d hd => hUniq d hd.1⟩
  intro e he
  obtain ⟨p,hpS,hpe⟩ := he
  have hCutFree : U c ⊆ cutComplement A κ := by
    intro q hq
    rw [(Q).image_eq] at hq
    exact hq.choose
  have hpFront : p ∈ frontier (U c) := ⟨closure_mono hSc hpS,fun hp => hCutFree (interior_subset hp) e hpe⟩
  rw [(Cuts.region o X κ hκ c).frontier_image] at hpFront
  obtain ⟨j,hj⟩ := mem_iUnion.mp hpFront
  rw [(Q).boundary_eq] at hj
  let d := ((Q).halfSideEquiv c j).val.1
  have hd : d = e := by
    by_contra hne
    have hdis := (AC.disjoint_iff g n X (κ d) (κ e) ((T.orbit_injective o X κ hκ).ne hne)).mp
      (T.orbit_disjoint o X κ hκ d e hne)
    exact Set.disjoint_left.mp hdis hj hpe
  let b := ((Q).halfSideEquiv c j).val.2
  refine ⟨b,?_⟩
  have hh := ((Q).halfSideEquiv c j).property
  change (T.cut o).edgeVertex (d,b) = c at hh
  rwa [hd] at hh

/-- The two marked endpoint labels of the same actual connecting arc are
incident to one original cut piece. When the labels are distinct the
result records distinct half-sides on that piece. -/
theorem moving_edge_connecting_arc_actual_endpoint_incidences
    (a : ℝ → (B).surface.Point) (ha : Continuous a) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (hArc : a '' Ioo 0 ℓ ⊆ cutComplement A κ)
    (i j : Fin k) (hi : a 0 ∈ C i) (hj : a ℓ ∈ C j) :
    ∃ (c : Fin (T.cut o).components) (b₀ b₁ : Fin 2),
      a '' Ioo 0 ℓ ⊆ U c ∧ (T.cut o).edgeVertex (i,b₀) = c ∧
      (T.cut o).edgeVertex (j,b₁) = c ∧ (i ≠ j → (i,b₀) ≠ (j,b₁)) := by
  have hne := (nonempty_Ioo.mpr hℓ).image a
  have hpre : IsPreconnected (a '' Ioo 0 ℓ) := isPreconnected_Ioo.image a ha.continuousOn
  obtain ⟨c,⟨hSc,hInc⟩,_⟩ := moving_edge_contact_actual_half_side A T AC Cuts o X κ hκ
    (a '' Ioo 0 ℓ) hne hpre hArc
  have hl : (0:ℝ) ∈ closure (Ioo 0 ℓ) := by
    rw [closure_Ioo hℓ.ne]
    exact ⟨le_rfl,hℓ.le⟩
  have hr : ℓ ∈ closure (Ioo 0 ℓ) := by
    rw [closure_Ioo hℓ.ne]
    exact ⟨hℓ.le,le_rfl⟩
  obtain ⟨b₀,h₀⟩ := hInc i ⟨a 0,mem_closure_image ha.continuousAt hl,hi⟩
  obtain ⟨b₁,h₁⟩ := hInc j ⟨a ℓ,mem_closure_image ha.continuousAt hr,hj⟩
  exact ⟨c,b₀,b₁,hSc,h₀,h₁,fun hne h => hne (congrArg Prod.fst h)⟩

end WP.V5.Stage1.LeafNeighborhood
