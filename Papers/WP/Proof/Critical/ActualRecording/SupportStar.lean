import Papers.WP.Proof.Critical.ActualNonsimpleSupport.Recording
import Papers.WP.Proof.Local.ActualSlot.Cut
import Papers.WP.Proof.Critical.ActualRecording.SideMultiplicity

/-! The actual nonsimple single-curve support produces a star cut, with its
complete half-side catalogue and the original Euler/cusp allocation. The
support-to-cut completion/slot identification is NOT inferred from same image. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u v w z
open scoped Classical
namespace WP.V5.Stage1.ActualRecording
open Set WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortFullFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.CutSlot WP.V5.Stage1.NonsimpleArea
open scoped BigOperators

/-- Every complete formal side keeps the physical length of its original
cut edge, including the two distinct sides of a self-gluing. -/
theorem actual_slot_physical_length
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin r → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components)
    (j : Fin (R.piece c).model.boundaries) :
    (R.piece c).model.curves.length ((R.piece c).boundary.curve j) =
      H.length (κ ((R.halfSideEquiv c j).val.1)) := by
  rw [← (R.piece c).length_preserved, R.boundary_eq, A.length_eq]

/-- The full formal-boundary fibre over one ORIGINAL ambient primitive
class has cardinal2 exactly for a self-edge and cardinal1 otherwise. The
actual orbit's injectivity identifies classes; formal slots are never removed. -/
theorem actual_boundary_projection_fiber_card
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin r → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components)
    (hStar : ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c) (e : Fin r) :
    (Finset.univ.filter (fun j : Fin (R.piece c).model.boundaries =>
      (R.piece c).primitiveProjection ((R.piece c).boundary.curve j) =
        A.primitiveEquiv g n X (κ e))).card =
      if e ∈ selfEdges (T.cut o) c then 2 else 1 := by
  classical
  have hf : Finset.univ.filter (fun j : Fin (R.piece c).model.boundaries =>
      (R.piece c).primitiveProjection ((R.piece c).boundary.curve j) =
        A.primitiveEquiv g n X (κ e)) = pairFiber (T.cut o) c (R.halfSideEquiv c) e := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,mem_pairFiber,R.boundary_eq]
    exact ⟨fun h => T.orbit_injective o X κ hκ ((A.primitiveEquiv g n X).injective h),
      fun h => congrArg (fun t => A.primitiveEquiv g n X (κ t)) h⟩
  rw [hf]
  exact edge_fiber_card _ _ _ hStar e

/-- Actual frontier geometry supplies the star needed by the exact slot
record. Both carrier slots of a self-edge survive, with one physical edge. -/
theorem support_cut_star_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n r : ℕ}
    (o : T.Orbit g n r) (X : G.Moduli g n (fun _ => 0))
    (κ : Fin r → H.Primitive g n X) (hκ : T.orbitMem o X κ)
    (R : CutComponentRealization A T o X κ hκ) (c : Fin (T.cut o).components)
    (Q : IntrinsicPiece (A.model g n X)) (QD : IntrinsicRegionData (A.model g n X) Q)
    (RD : IntrinsicRegionData (A.model g n X) (R.piece c))
    (hImage : Q.point '' intrinsicInterior Q.model =
      (R.piece c).point '' intrinsicInterior (R.piece c).model)
    (hCover : ∀ e : Fin r, ∃ j : Fin Q.model.boundaries,
      Q.primitiveProjection (Q.boundary.curve j) = A.primitiveEquiv g n X (κ e))
    (hLarge : (T.cut o).genus c + (R.piece c).model.boundaries < g) :
    (∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c) ∧
    ∃ hExterior : ∃ i, oppositeVertex (T.cut o) c (R.halfSideEquiv c) i ≠ c,
      (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExterior).AdmissibleAllocation g n
        ((T.cut o).genus c) (cuspCount (T.cut o) c)
        (blockGenus (T.cut o) c (R.halfSideEquiv c))
        (blockCusps (T.cut o) c (R.halfSideEquiv c)) ∧
      r + (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExterior).selfPairs =
        (R.piece c).model.boundaries ∧
      (∀ e, (pairFiber (T.cut o) c (R.halfSideEquiv c) e).card =
        if e ∈ selfEdges (T.cut o) c then 2 else 1) := by
  have hStar := WP.V5.Local.ActualSlot.cut_edges_touch_component A AC o X κ hκ R c
    Q QD RD hImage hCover
  obtain ⟨hExt,hAlloc⟩ := actual_orbit_large_genus_allocation T o c (R.halfSideEquiv c)
    hStar hLarge
  exact ⟨hStar,hExt,hAlloc,edge_count_add_pairs _ _ _ hStar hExt,
    edge_fiber_card _ _ _ hStar⟩

/-- The constructed original support's complete boundary cut automatically
has the star and source allocation. The physical large-genus threshold is
independent of the number of cusps; no density restriction is added. The slots
in the record are the SAME actual cut realization's complete half-sides. -/
theorem exists_single_curve_star_record
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _ => 0)) (γ : H.Primitive g n X)
    (hns : ¬H.simple γ) (L : ℝ) (hlength : H.length γ ≤ L)
    (hlarge : 2 * L / Real.pi + 2 < (g : ℝ)) :
    ∃ Q : SingleCurvePieceData (A.model g n X) (A.primitiveEquiv g n X γ),
      IntrinsicRegionData (A.model g n X) Q.piece ∧
      IntrinsicBoundaryData (A.model g n X) Q.piece ∧
      (∃ β : Q.piece.model.curves.Primitive,
        Q.piece.primitiveProjection β = A.primitiveEquiv g n X γ ∧
        Q.piece.model.curves.trace β ⊆ intrinsicInterior Q.piece.model ∧
        FullFilling Q.piece.model Q.piece.boundary β) ∧
      ∃ r : ℕ, 1 ≤ r ∧ r ≤ Nat.ceil (2 * L / Real.pi + 2) ∧
        ∃ κ : Fin r → H.Primitive g n X, ∃ o : T.Orbit g n r,
          ∃ hκ : T.orbitMem o X κ,
          (∑ e, H.length (κ e)) ≤ 2 * L ∧
          (∀ j : Fin Q.piece.model.boundaries, ∃! e : Fin r,
            A.primitiveEquiv g n X (κ e) =
              Q.piece.primitiveProjection (Q.piece.boundary.curve j)) ∧
          (∀ e : Fin r, ∃ j : Fin Q.piece.model.boundaries,
            A.primitiveEquiv g n X (κ e) =
              Q.piece.primitiveProjection (Q.piece.boundary.curve j)) ∧
          ∀ R : CutComponentRealization A T o X κ hκ,
            ∀ _RD : ∀ c, IntrinsicRegionData (A.model g n X) (R.piece c),
            ∃ c : Fin (T.cut o).components,
              Q.piece.point '' intrinsicInterior Q.piece.model =
                (R.piece c).point '' intrinsicInterior (R.piece c).model ∧
              ((R.piece c).model.negativeEuler : ℝ) ≤ 2 * L / Real.pi ∧
              (∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c) ∧
              ∃ hExterior : ∃ i, oppositeVertex (T.cut o) c (R.halfSideEquiv c) i ≠ c,
                (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExterior).AdmissibleAllocation g n
                  ((T.cut o).genus c) (cuspCount (T.cut o) c)
                  (blockGenus (T.cut o) c (R.halfSideEquiv c))
                  (blockCusps (T.cut o) c (R.halfSideEquiv c)) ∧
                r + (toSlotPattern (T.cut o) c (R.halfSideEquiv c) hExterior).selfPairs =
                  (R.piece c).model.boundaries ∧
                (∀ e, (pairFiber (T.cut o) c (R.halfSideEquiv c) e).card =
                  if e ∈ selfEdges (T.cut o) c then 2 else 1) := by
  have hL : 0 ≤ L := (H.length_pos γ).le.trans hlength
  have hsmall : L / Real.pi + 1 < (g : ℝ) := by
    have hq : 0 ≤ L / Real.pi := div_nonneg hL Real.pi_pos.le
    nlinarith [show 2 * L / Real.pi = 2 * (L / Real.pi) by ring]
  obtain ⟨Q,QD,QB,hfill,_hproper,_hb,r,hr,hcap,κ,o,hκ,hlen,hsides,hcover,hpiece⟩ :=
    exists_short_nonempty_filling_cut A T AC X γ hns L hlength hsmall
  refine ⟨Q,QD,QB,hfill,r,hr,hcap,κ,o,hκ,hlen,hsides,hcover,?_⟩
  intro R RD
  obtain ⟨c,⟨hImage,hEuler⟩,_hunique⟩ := hpiece R RD
  have hgenus := R.genus_eq c
  have he := (R.piece c).model.euler_eq
  have hbound : (T.cut o).genus c + (R.piece c).model.boundaries ≤
      (R.piece c).model.negativeEuler + 2 := by omega
  have hboundR : ((T.cut o).genus c : ℝ) + ((R.piece c).model.boundaries : ℝ) ≤
      ((R.piece c).model.negativeEuler : ℝ) + 2 := by exact_mod_cast hbound
  have hLarge : (T.cut o).genus c + (R.piece c).model.boundaries < g := by
    exact_mod_cast (show ((T.cut o).genus c : ℝ) + ((R.piece c).model.boundaries : ℝ) <
      (g : ℝ) by linarith)
  obtain ⟨hStar,hExt,hAlloc,hEdges,hFib⟩ := support_cut_star_record A T AC o X κ hκ R c
    Q.piece QD (RD c) hImage (fun e => by
      obtain ⟨j,hj⟩ := hcover e
      exact ⟨j,hj.symm⟩) hLarge
  exact ⟨c,hImage,hEuler,hStar,hExt,hAlloc,hEdges,hFib⟩

end WP.V5.Stage1.ActualRecording
