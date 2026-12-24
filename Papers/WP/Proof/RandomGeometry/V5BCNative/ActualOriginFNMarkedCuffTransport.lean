import Papers.WP.Proof.Local.WeilPetersson.ActualMarkedCuspGeometry
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalMarkedTransportedAxes
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalCutMarkedEquivarianceBetween
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphCuspUniqueness

/-! A literal marked Fenchel--Nielsen cuff and its actual geodesic on a
represented marked surface carry isomorphic cut trees. The same peripheral
words select the same chambers under that geometrically sourced isomorphism. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WPSource WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CuspLabels (parabolic_not_axial)
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (rho : MarkedRepresentation P)

local notation "Δ" => markedImage rho
local notation "f" => markedImageDeckEquiv rho
local notation "C[" a "]" => (fun _ : Fin 1 => a)

/-- The exact represented cuff exists, with the actual simple lift tree and
the original marked incidence at every physical deck translate. -/
theorem actual_origin_marked_cuff_cut_tree (a : PSLAxis R.val)
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period)) :
    ∃ (b : PSLAxis (Δ)) (E : dualGraph R.val C[a] ≃g dualGraph (Δ) C[b]),
      b.deck = (f) a.deck ∧ IsSimpleCut (Δ) C[b] ∧
      (∀ d : Deck R.val, ∀ x : Vertex R.val C[a], E (d • x) = (f) d • E x) ∧
      ∀ (d : Deck R.val) (x : Vertex R.val C[a]),
        (orderedLiftedWall R.val C[a] 0 d).val ⊆ frontier (CutTree.componentRegion R.val C[a] x) ↔
          (orderedLiftedWall (Δ) C[b] 0 ((f) d)).val ⊆
            frontier (CutTree.componentRegion (Δ) C[b] (E x)) := by
  obtain ⟨F,hF,hAct⟩ := rho.property.marking
  have hC : IsSimpleCut R.val C[a] :=
    ⟨fun _ => hSimple,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  have hAx : IsAxial (a.deck : PSL2) := ⟨a.axis,a.isometry,a.period,a.period_pos,a.translates⟩
  have hne : ((f) a.deck : PSL2) ≠ 1 := by
    intro h
    apply axial_ne_one hAx
    exact congrArg Subtype.val ((f).injective ((Subtype.ext h).trans (f).map_one.symm))
  have hAx' : IsAxial ((f) a.deck : PSL2) := by
    by_contra h
    have hp := (parabolic_iff_not_axial_of_deck (Δ) _ ((f) a.deck).property hne).mpr h
    exact (parabolic_not_axial ((rho.property.typePreserving a.deck).mp hp)) hAx
  have hMove (g : Deck R.val) (z : ℍ) : F ((g : PSL2) • z) = ((f) g : PSL2) • F z :=
    hAct g z
  obtain ⟨B,hB,hBC⟩ := exists_geometrically_transported_simple_axes R.val (Δ) C[a] hC
    (f) F hMove (fun _ => hAx')
  let b := B 0
  have he : B = C[b] := funext fun j => congrArg B (Subsingleton.elim j 0)
  have hDeck (i : Fin 1) : (C[b] i).deck = (f) (C[a] i).deck := hB 0
  have hS : IsSimpleCut (Δ) C[b] := he ▸ hBC
  obtain ⟨E,hEquiv,hInc⟩ := exists_original_transported_chamber_equiv
    R.val (Δ) C[a] C[b] hC hS 0 (f) hDeck R.property.2 F hF hMove
  let W := originalTransportedWallEquiv R.val (Δ) C[a] C[b] hC hS (f) hDeck
  let I : dualGraph R.val C[a] ≃g dualGraph (Δ) C[b] := by
    refine ⟨E,?_⟩
    intro x y
    constructor
    · rintro ⟨hxy,K,hx,hy⟩
      obtain ⟨L,rfl⟩ := W.surjective K
      exact ⟨fun h => hxy (congrArg E h),(L : LiftedWall R.val C[a]),
        (hInc x L).mpr hx,(hInc y L).mpr hy⟩
    · rintro ⟨hxy,L,hx,hy⟩
      exact ⟨fun h => hxy (E.injective h),W L,(hInc x L).mp hx,(hInc y L).mp hy⟩
  refine ⟨b,I,hB 0,hS,hEquiv,fun d x => ?_⟩
  have h := hInc x (orderedLiftedWall R.val C[a] 0 d)
  rwa [originalTransportedWallEquiv_ordered] at h

/-- The exact cusp chamber is determined by its actual marked
peripheral; therefore a marked cut-tree isomorphism sends it to
the chamber of the corresponding true developed cusp. -/
theorem actual_origin_marked_cusp_chamber_of_fixed
    (a : PSLAxis R.val) (b : PSLAxis (Δ)) (hS : IsSimpleCut (Δ) C[b])
    (E : Vertex R.val C[a] ≃ Vertex (Δ) C[b])
    (hE : ∀ d : Deck R.val, ∀ x : Vertex R.val C[a], E (d • x) = (f) d • E x)
    (d : Deck R.val) (hp : IsParabolicPSL (d : PSL2))
    (x : Vertex R.val C[a]) (y : Vertex (Δ) C[b]) (hx : d • x = x) (hy : (f) d • y = y) :
    E x = y := by
  obtain ⟨c,_,hc⟩ := parabolic_fixes_unique_native_component (Δ) C[b] hS ((f) d)
    ((rho.property.typePreserving d).mpr hp)
  have hEx : (f) d • E x = E x := by rw [←hE,hx]
  exact (hc (E x) hEx).trans (hc y hy).symm

end WP.V5.Brownian.BC
