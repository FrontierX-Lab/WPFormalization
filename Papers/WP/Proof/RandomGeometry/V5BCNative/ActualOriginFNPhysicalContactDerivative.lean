import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCutWallOrientation
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNSideContactWeights
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginFNCuffInsertionInvariance

/-! The exact derivative of an original quotient side on a genuine FN
twist is a finite sum of its distinct marked physical wall contacts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped UpperHalfPlane MatrixGroups BigOperators

namespace WP.V5.Brownian.BC

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CutTree WP.V5.Local.WPSource
open WP.V5.RootedHolonomy.PositiveFrame (project)
open WP.Geometry.HyperbolicModel.Axial.AxisClassification

variable {R : CofiniteSurfaceGroup} {Δ : SurfaceGroup} {n : ℕ}
  (S : LabelledCuspGeometry Δ n) (i : Fin n) (a : PSLAxis R.val) (D : CutSides a) (b : PSLAxis Δ)

local notation "A" => (fun _ : Fin 1 => a)
local notation "B" => (fun _ : Fin 1 => b)
local notation "T" => dualGraph R.val A
local notation "Contact" => ActualOriginAxialBaseWallContacts S i b

/-- When the literal image of each original side-path dart is a recorded
physical tile contact, the exact side derivative sums those true contacts.
Each insertion keeps its original oriented dart and every other contact
has coefficient zero for that side. -/
theorem actual_origin_fn_side_derivative_on_distinct_physical_contacts
    [Fintype Contact] [DecidableEq (ActualOriginQuotientFanCell S i)]
    (hSimple : InjOn (projection R.val ∘ a.axis) (Ico 0 a.period))
    (rho : Representation R) (sigma : ℝ → Representation R) (Q : SL(2, ℝ))
    (hSep : SeparatingPresentation.{0} D)
    (hTw : ∀ t, SeparatingTwistRelation D rho (sigma t) Q t)
    {x y : Vertex R.val A} (p : (T).Walk x y) (hp : p.IsPath)
    (d e : Deck R.val) (hd : d • x = x) (he : e • y = y)
    (M N : SL(2, ℝ)) (M' N' : ℝ → SL(2, ℝ)) (q r : ℝ) (hq : q ≠ 0) (hr : r ≠ 0)
    (hMinor : M 1 0 * N 1 1 - M 1 1 * N 1 0 ≠ 0)
    (hM : project M * rho.hom d * (project M)⁻¹ = project (unipotent q))
    (hN : project N * rho.hom e * (project N)⁻¹ = project (unipotent r))
    (hM' : ∀ t, project (M' t) * (sigma t).hom d * (project (M' t))⁻¹ = project (unipotent q))
    (hN' : ∀ t, project (N' t) * (sigma t).hom e * (project (N' t))⁻¹ = project (unipotent r))
    (tile : ActualOriginQuotientFanCell S i) (F : LiftedWall R.val A ≃ LiftedWall Δ B)
    (hContact : ∀ dart ∈ p.darts, ∃ c : Contact,
      c.val = (tile, F (actualOriginCutDartWall A dart))) :
    ∃ (L : List (SL(2, ℝ) × ℝ)) (hLen : L.length = p.darts.length)
      (wall : Fin L.length → Contact) (weight : Contact → ℝ),
      List.Forall₂ (ActualOriginFNCutDartMatches a D rho Q) p.darts L ∧
      (∀ j, (wall j).val =
        (tile, F (actualOriginCutDartWall A (p.darts.get (Fin.cast hLen j))))) ∧
      (∀ j, weight (wall j) = actualOriginCuffLambdaInsertion M N (L.get j)) ∧
      (∀ c ∉ range wall, weight c = 0) ∧
      HasDerivAt (fun t => Real.log (actualOriginPhysicalLambda (M' t) (N' t)))
        (∑ c ∈ Finset.univ.filter (fun c : Contact => c.val.1 = tile), weight c) 0 := by
  obtain ⟨L,hLen,hDarts,_,hRead⟩ := actual_origin_twist_lambda_from_signed_chamber_walk a D
    hSimple rho sigma Q hSep hTw p d e hd he M N M' N' q r hq hr hM hN hM' hN'
  have hCut : IsSimpleCut R.val A :=
    ⟨fun _ => hSimple,fun j k h => (h (Subsingleton.elim j k)).elim⟩
  have hLen' : L.length = p.darts.length := by rwa [SimpleGraph.Walk.length_darts]
  let g (j : Fin L.length) := p.darts.get (Fin.cast hLen' j)
  have hHave (j : Fin L.length) :
      ∃ c : Contact, c.val = (tile, F (actualOriginCutDartWall A (g j))) :=
    hContact (g j) (List.get_mem _ _)
  choose wall hWall using hHave
  have hInj : Function.Injective wall := by
    intro j k h
    have hEq := congrArg (fun c : Contact => c.val.2) h
    rw [hWall j,hWall k] at hEq
    have hW := F.injective hEq
    have hn := (actual_origin_cut_path_wall_list_nodup A hCut p hp).injective_get
    let hCast : Fin L.length → Fin (p.darts.map (actualOriginCutDartWall A)).length :=
      Fin.cast (hLen'.trans (List.length_map (actualOriginCutDartWall A)).symm)
    have hEq' : (p.darts.map (actualOriginCutDartWall A)).get (hCast j) =
        (p.darts.map (actualOriginCutDartWall A)).get (hCast k) := by
      simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast,g,hCast] using hW
    exact (Fin.cast_injective _) (hn hEq')
  let J := L.map (actualOriginCuffLambdaInsertion M N)
  let cast : Fin J.length ≃ Fin L.length :=
    finCongr (List.length_map (actualOriginCuffLambdaInsertion M N))
  let contacts := Finset.univ.filter (fun c : Contact => c.val.1 = tile)
  have hIn (j : Fin J.length) : wall (cast j) ∈ contacts := by
    have h : (wall (cast j)).val.1 = tile := congrArg Prod.fst (hWall (cast j))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (wall (cast j)),h⟩
  obtain ⟨w,hValue,hZero,hSum⟩ := actual_origin_fn_side_list_contact_weights contacts J
    (wall ∘ cast) (hInj.comp cast.injective) hIn
  refine ⟨L,hLen',wall,w,hDarts,hWall,?_,?_,?_⟩
  · intro j
    have h := hValue (cast.symm j)
    change w (wall (cast (cast.symm j))) = J.get (cast.symm j) at h
    rw [cast.apply_symm_apply] at h
    simpa only [List.get_eq_getElem,List.getElem_map,Fin.val_cast,finCongr_symm_apply,J,cast]
      using h
  · intro c hc
    apply hZero c
    rintro ⟨j,hj⟩
    exact hc ⟨cast j,hj⟩
  · change HasDerivAt _ (∑ c ∈ contacts, w c) 0
    rw [hSum]
    exact actual_origin_fn_log_lambda_derivative_eq_insertion_sum M N L M' N' hMinor hRead

end WP.V5.Brownian.BC
