import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNMarkedCuffTransport
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutPathWallSigns
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutCuspChambers

/-! The actual represented ideal geodesic crosses exactly the physical
wall lifts of the original marked singleton-cut chamber path. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped MatrixGroups UpperHalfPlane

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WPSource
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Local.BasedCarrier
open WP.Geometry.HyperbolicMargulis (inFrame)
open WP.V5.Local.ConformalWitness.CuspDiskFamily (isParabolicPSL_ne_one)

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n}
  (rho : MarkedRepresentation P)

local notation "Δ" => markedImage rho
local notation "F" => markedImageDeckEquiv rho
local notation "C[" a "]" => (fun _ : Fin 1 => a)
local notation "K[" A "]" =>
  kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) Complex.I

/-- Original chamber path edges are precisely the true crossings of
the corresponding developed ideal arc in the represented surface. -/
theorem actual_origin_marked_cuff_chord_hits_iff_original_path_edge
    (a : PSLAxis R.val) (b : PSLAxis (Δ)) (hS : IsSimpleCut (Δ) C[b])
    (E : dualGraph R.val C[a] ≃g dualGraph (Δ) C[b])
    (hE : ∀ d : Deck R.val, ∀ x : Vertex R.val C[a], E (d • x) = (F) d • E x)
    (hInc : ∀ (d : Deck R.val) (x : Vertex R.val C[a]),
      (orderedLiftedWall R.val C[a] 0 d).val ⊆ frontier (CutTree.componentRegion R.val C[a] x) ↔
        (orderedLiftedWall (Δ) C[b] 0 ((F) d)).val ⊆
          frontier (CutTree.componentRegion (Δ) C[b] (E x)))
    (g : Deck R.val) {c₀ c₁ : Vertex R.val C[a]} (hc : c₀ ≠ c₁)
    (hc₀ : (orderedLiftedWall R.val C[a] 0 g).val ⊆
      frontier (CutTree.componentRegion R.val C[a] c₀))
    (hc₁ : (orderedLiftedWall R.val C[a] 0 g).val ⊆
      frontier (CutTree.componentRegion R.val C[a] c₁))
    {x y : Vertex R.val C[a]} (p : (dualGraph R.val C[a]).Walk x y) (hp : p.IsPath)
    (d e : Deck R.val) (hd : d • x = x) (he : e • y = y)
    (hdPar : IsParabolicPSL (d : PSL2)) (hePar : IsParabolicPSL (e : PSL2))
    (l : SL2Lift (Deck (Δ))) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (M N : SL(2, ℝ)) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hM : inFrame M (l.equivalence.symm ((F) d)).val = unipotent q ∨
      inFrame M (l.equivalence.symm ((F) d)).val = -unipotent q)
    (hN : inFrame N (l.equivalence.symm ((F) e)).val = unipotent r ∨
      inFrame N (l.equivalence.symm ((F) e)).val = -unipotent r)
    (hP : K[M] ≠ K[N]) :
    s(c₀,c₁) ∈ p.edges ↔
      ∃ z ∈ (orderedLiftedWall (Δ) C[b] 0 ((F) g)).val, klein z ∈ openSegment ℝ K[M] K[N] := by
  let L := orderedLiftedWall (Δ) C[b] 0 ((F) g)
  let m := l.equivalence.symm ((F) d)
  let n := l.equivalence.symm ((F) e)
  have hne (k : Deck R.val) (hk : IsParabolicPSL (k : PSL2)) :
      l.equivalence.symm ((F) k) ≠ 1 := by
    intro h
    have hc' := congrArg l.equivalence h
    rw [MulEquiv.apply_symm_apply,map_one] at hc'
    have hOne := (F).injective (hc'.trans (F).map_one.symm)
    exact isParabolicPSL_ne_one hk (congrArg Subtype.val hOne)
  obtain ⟨X,_,_,_,hX,hXm,hXL⟩ :=
    actual_origin_cut_parabolic_chamber (Δ) l C[b] m (hne d hdPar) M q hq hM
  obtain ⟨Y,_,_,_,hY,hYn,hYL⟩ :=
    actual_origin_cut_parabolic_chamber (Δ) l C[b] n (hne e hePar) N r hr hN
  have hx : E x = X := actual_origin_marked_cusp_chamber_of_fixed rho a b hS
    E.toEquiv hE d hdPar x X hd (by simpa only [m,MulEquiv.apply_symm_apply] using hX)
  have hy : E y = Y := actual_origin_marked_cusp_chamber_of_fixed rho a b hS
    E.toEquiv hE e hePar y Y he (by simpa only [n,MulEquiv.apply_symm_apply] using hY)
  let T := p.map E.toHom
  have hT : T.IsPath := hp.map E.injective
  have hU (A : SL(2, ℝ)) : ‖K[A]‖ ≤ 1 := by
    have hz := kleinAction_maps_closedDisk (Matrix.SpecialLinearGroup.mapGL ℝ A)
      (show Complex.I ∈ Metric.closedBall 0 1 by simp)
    simpa using hz
  have hHit := actual_origin_cut_ideal_chord_hits_iff_path_edge (Δ) C[b] hS L
    (fun h => hc (E.injective h)) ((hInc g c₀).mp hc₀) ((hInc g c₁).mp hc₁) T hT hP
    (hU M) (hU N) (hx.symm ▸ hXm) (hy.symm ▸ hYn) (hXL L) (hYL L)
  rw [←hHit]
  change s(c₀,c₁) ∈ p.edges ↔ s(E c₀,E c₁) ∈ (p.map E.toHom).edges
  rw [SimpleGraph.Walk.edges_map]
  change s(c₀,c₁) ∈ p.edges ↔
    Sym2.map (fun x => E x) s(c₀,c₁) ∈ p.edges.map (Sym2.map (fun x => E x))
  exact (List.mem_map_of_injective (Sym2.map.injective E.injective)).symm

end WP.V5.Brownian.BC
