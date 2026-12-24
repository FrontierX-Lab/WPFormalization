import Papers.WP.Proof.Topology.PlanarNestedAnnulus
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic.FinCases

/-! Relative Jordan cut-and-reglue on a common actual outer disk. -/

noncomputable section

set_option autoImplicit false
open Set Function Metric Schoenflies
open WP.External.ShortLoopStraighteningGeometry WP.External.ShortComplementaryRegionGeometry
open WP.Topology.PlanarDiskRegion WP.Topology.PlanarDiskBoundaryParameters
open scoped Topology unitInterval

namespace WP.Topology.PlanarRelativeJordanChange

/-- Compatible homeomorphisms on finite closed covers glue with their
prescribed pointwise values. -/
theorem glue_closed_homeomorphs {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} [Finite ι]
    (S : ι → Set X) (T : ι → Set Y) (hs : ∀ i, IsClosed (S i)) (ht : ∀ i, IsClosed (T i))
    (hS : (⋃ i, S i) = univ) (hT : (⋃ i, T i) = univ)
    (e : (i : ι) → S i ≃ₜ T i)
    (hForward : ∀ i j (x : X) (hi : x ∈ S i) (hj : x ∈ S j),
      (e i ⟨x,hi⟩ : Y) = (e j ⟨x,hj⟩ : Y))
    (hReverse : ∀ i j (y : Y) (hi : y ∈ T i) (hj : y ∈ T j),
      ((e i).symm ⟨y,hi⟩ : X) = ((e j).symm ⟨y,hj⟩ : X)) :
    ∃ H : X ≃ₜ Y, ∀ i (x : S i), H x = (e i x : Y) := by
  have hInS (x : X) : ∃ i, x ∈ S i := mem_iUnion.mp (hS.symm ▸ mem_univ x)
  have hInT (y : Y) : ∃ i, y ∈ T i := mem_iUnion.mp (hT.symm ▸ mem_univ y)
  let f (x : X) : Y := e (hInS x).choose ⟨x,(hInS x).choose_spec⟩
  let g (y : Y) : X := (e (hInT y).choose).symm ⟨y,(hInT y).choose_spec⟩
  have hfEq (i : ι) (x : S i) : f x = (e i x : Y) :=
    hForward _ i x (hInS x).choose_spec x.property
  have hgEq (i : ι) (y : T i) : g y = ((e i).symm y : X) :=
    hReverse _ i y (hInT y).choose_spec y.property
  have hfS (i : ι) : ContinuousOn f (S i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun x : S i => f x)
    have h : (fun x : S i => f x) = Subtype.val ∘ e i := funext (hfEq i)
    rw [h]
    exact continuous_subtype_val.comp (e i).continuous
  have hgT (i : ι) : ContinuousOn g (T i) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun y : T i => g y)
    have h : (fun y : T i => g y) = Subtype.val ∘ (e i).symm := funext (hgEq i)
    rw [h]
    exact continuous_subtype_val.comp (e i).symm.continuous
  have hf := (locallyFinite_of_finite S).continuousOn_iUnion hs hfS
  have hg := (locallyFinite_of_finite T).continuousOn_iUnion ht hgT
  rw [hS,continuousOn_univ] at hf
  rw [hT,continuousOn_univ] at hg
  have hgf (x : X) : g (f x) = x := by
    obtain ⟨i,hi⟩ := hInS x
    let w : S i := ⟨x,hi⟩
    change g (f w) = w.val
    rw [hfEq i w, hgEq i (e i w), Homeomorph.symm_apply_apply]
  have hfg (y : Y) : f (g y) = y := by
    obtain ⟨i,hi⟩ := hInT y
    let w : T i := ⟨y,hi⟩
    change f (g w) = w.val
    rw [hgEq i w, hfEq i ((e i).symm w), Homeomorph.apply_symm_apply]
  exact ⟨⟨⟨f,g,hgf,hfg⟩,hf,hg⟩,hfEq⟩

local notation "P" => WP.Topology.PlanarJordanBridge.complexPlaneHomeomorph

private theorem circle_trace_eq {f : ClosedLoop ℂ} :
    range f.circleMap = f.trace := by
  apply Set.Subset.antisymm
  · rintro y ⟨z,rfl⟩
    induction z using Quot.ind with
    | _ t => exact ⟨t,rfl⟩
  · rintro y ⟨z,rfl⟩
    exact ⟨Quot.mk _ z,rfl⟩

private theorem isClosed_disk_image {f : ClosedLoop ℂ} (D : DiskBoundedBy f) :
    IsClosed (range D.map) := by
  let _ : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp
    (show IsCompact (ClosedDisk) from isCompact_closedBall (0 : ℂ) 1)
  exact (isCompact_range D.map.continuous).isClosed

private theorem circle_point_mem_disk {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    (z : LoopCircle) : f.circleMap z ∈ range D.map := by
  have htrace := WP.Topology.PuncturedDisk.circleMap_mem_trace f z
  rw [← D.frontier_eq] at htrace
  exact (isClosed_disk_image D).closure_eq ▸ htrace.1

/-- Extend the chosen boundary parametrization to the actual ambient plane,
with the closed bounded regions mapped onto one another. -/
theorem exists_jordan_homeomorph {f g : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g) (ρ : LoopCircle ≃ₜ LoopCircle) :
    ∃ G : ℂ ≃ₜ ℂ, G '' range D.map = range E.map ∧
      ∀ z : LoopCircle, G (f.circleMap z) = g.circleMap (ρ z) := by
  let j : ↥(boundary D) ≃ₜ ↥(boundary E) :=
    ((boundaryCoordinates D).symm.trans ρ).trans (boundaryCoordinates E)
  obtain ⟨F,hF⟩ := jordan_schoenflies_of_homeomorph
    (isJordanCurve_boundary D) (isJordanCurve_boundary E) j
  have hBorder : F '' boundary D = boundary E := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      simpa only [hF ⟨x,hx⟩] using (j ⟨x,hx⟩).property
    · intro hy
      let x := j.symm ⟨y,hy⟩
      refine ⟨x.val,x.property,?_⟩
      exact (hF x).trans (congrArg Subtype.val (j.apply_symm_apply ⟨y,hy⟩))
  have hDisk : F '' diskImage D = diskImage E := by
    rw [diskImage_eq_boundary_union_inside, Set.image_union, PlanarSquareNormalization.image_inside,
      hBorder, diskImage_eq_boundary_union_inside]
  let G : ℂ ≃ₜ ℂ := (P).trans (F.trans (P).symm)
  have hImg : G '' range D.map = range E.map := by
    have hG : (P : ℂ → Plane) ∘ G = F ∘ (P : ℂ → Plane) :=
      funext (fun x => (P).apply_symm_apply (F ((P) x)))
    have himage : (P : ℂ → Plane) '' (G '' range D.map) =
        (P : ℂ → Plane) '' range E.map := by
      calc
        (P : ℂ → Plane) '' (G '' range D.map) = F '' ((P : ℂ → Plane) '' range D.map) := by
          simp only [Set.image_image]
          exact congrArg (fun m : ℂ → Plane => m '' range D.map) hG
        _ = (P : ℂ → Plane) '' range E.map := hDisk
    exact Set.image_injective.mpr (P).injective himage
  refine ⟨G,hImg,fun z => ?_⟩
  apply (P).injective
  change (P) ((P).symm (F ((P) (f.circleMap z)))) = _
  rw [Homeomorph.apply_symm_apply]
  simpa only [j,Homeomorph.trans_apply,Homeomorph.symm_apply_apply,boundaryCoordinates_coe]
    using hF (boundaryCoordinates D z)

private theorem disk_homeomorph_extending_circle {f g : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g) (ρ : LoopCircle ≃ₜ LoopCircle) :
    ∃ h : range D.map ≃ₜ range E.map,
      ∀ z : LoopCircle, (h ⟨f.circleMap z,circle_point_mem_disk D z⟩ : ℂ) =
        g.circleMap (ρ z) := by
  obtain ⟨G,hImg,hG⟩ := exists_jordan_homeomorph D E ρ
  exact ⟨(G.image (range D.map)).trans (Homeomorph.setCongr hImg),hG⟩

private def annulusCoordinates {f g : ClosedLoop ℂ} (A : AnnulusBetween f g) :
    (LoopCircle × unitInterval) ≃ₜ range A.map :=
  (A.map.continuous.isClosedEmbedding A.injective).toIsEmbedding.toHomeomorph

private theorem circle_point_not_mem_disk_interior {f : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (z : LoopCircle) : f.circleMap z ∉ interior (range D.map) := by
  have hz : f.circleMap z ∈ f.trace := circle_trace_eq ▸ mem_range_self z
  rw [←D.frontier_eq] at hz
  exact hz.2

private theorem circle_inner_mem_annulus {f o : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (O : DiskBoundedBy o) (hn : range D.map ⊆ interior (range O.map))
    (z : LoopCircle) : f.circleMap z ∈ range O.map \ interior (range D.map) :=
  ⟨interior_subset (hn (circle_point_mem_disk D z)),circle_point_not_mem_disk_interior D z⟩

private theorem circle_outer_mem_annulus {f o : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (O : DiskBoundedBy o) (hn : range D.map ⊆ interior (range O.map))
    (z : LoopCircle) : o.circleMap z ∈ range O.map \ interior (range D.map) :=
  ⟨circle_point_mem_disk O z,fun dz => circle_point_not_mem_disk_interior O z (hn (interior_subset dz))⟩

private theorem annulus_homeomorph_fixing_outer_circle {f g o : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g) (O : DiskBoundedBy o)
    (hD : range D.map ⊆ interior (range O.map)) (hE : range E.map ⊆ interior (range O.map)) :
    ∃ (h : ↥(range O.map \ interior (range D.map)) ≃ₜ ↥(range O.map \ interior (range E.map)))
      (ρ : LoopCircle ≃ₜ LoopCircle),
      (∀ z, (h ⟨f.circleMap z,circle_inner_mem_annulus D O hD z⟩ : ℂ) = g.circleMap (ρ z)) ∧
      (∀ z, (h ⟨o.circleMap z,circle_outer_mem_annulus D O hD z⟩ : ℂ) = o.circleMap z) := by
  obtain ⟨A,hA⟩ := PlanarNestedAnnulus.nested_annulus D O hD
  obtain ⟨B,hB⟩ := PlanarNestedAnnulus.nested_annulus E O hE
  let X := (annulusCoordinates A).trans (Homeomorph.setCongr hA)
  let Y := (annulusCoordinates B).trans (Homeomorph.setCongr hB)
  let ρ := A.endReparam.trans B.endReparam.symm
  let h := X.symm.trans ((ρ.prodCongr (Homeomorph.refl ↥unitInterval)).trans Y)
  refine ⟨h,ρ,?_,?_⟩
  · intro z
    have hInput : (⟨f.circleMap z,circle_inner_mem_annulus D O hD z⟩ :
        ↥(range O.map \ interior (range D.map))) = X (z,0) :=
      Subtype.ext (A.boundary_zero z).symm
    rw [hInput]
    change (Y (ρ (X.symm (X (z,0))).1,(X.symm (X (z,0))).2) : ℂ) = _
    rw [Homeomorph.symm_apply_apply]
    exact B.boundary_zero _
  · intro z
    let w := A.endReparam.symm z
    have hInput : (⟨o.circleMap z,circle_outer_mem_annulus D O hD z⟩ :
        ↥(range O.map \ interior (range D.map))) = X (w,1) :=
      Subtype.ext (by
        change _ = A.map (w,1)
        rw [A.boundary_one,show A.endReparam w = z from A.endReparam.apply_symm_apply z])
    rw [hInput]
    change (Y (ρ (X.symm (X (w,1))).1,(X.symm (X (w,1))).2) : ℂ) = _
    rw [Homeomorph.symm_apply_apply]
    change B.map (ρ w,1) = _
    rw [B.boundary_one]
    simp only [ρ,w,Homeomorph.trans_apply,Homeomorph.apply_symm_apply]

private theorem trace_of_closed_disk_boundary {f : ClosedLoop ℂ} (D : DiskBoundedBy f)
    {x : ℂ} (hx : x ∈ range D.map) (hn : x ∉ interior (range D.map)) :
    ∃ z : LoopCircle, f.circleMap z = x := by
  apply mem_range.mp
  rw [circle_trace_eq, ←D.frontier_eq]
  exact ⟨subset_closure hx,hn⟩

/-- Cut and reglue two Jordan loops within one original outer disk.
The resulting ambient map fixes the exterior pointwise, maps the
same closed bounded shore onto its counterpart, and sends each
point of the original curve through one circle homeomorphism. -/
theorem exists_relative_jordan_change {f g o : ClosedLoop ℂ}
    (D : DiskBoundedBy f) (E : DiskBoundedBy g) (O : DiskBoundedBy o)
    (hD : range D.map ⊆ interior (range O.map)) (hE : range E.map ⊆ interior (range O.map)) :
    ∃ (H : ℂ ≃ₜ ℂ) (ρ : LoopCircle ≃ₜ LoopCircle),
      EqOn H id (interior (range O.map))ᶜ ∧ H '' range D.map = range E.map ∧
      ∀ z, H (f.circleMap z) = g.circleMap (ρ z) := by
  obtain ⟨ann,ρ,hInner,hOuter⟩ := annulus_homeomorph_fixing_outer_circle D E O hD hE
  obtain ⟨disk,hDisk⟩ := disk_homeomorph_extending_circle D E ρ
  let C := range O.map
  let R (U : Set ℂ) (i : Fin 3) : Set ℂ := ![U,C \ interior U,(interior C)ᶜ] i
  let S := R (range D.map)
  let T := R (range E.map)
  let e : (i : Fin 3) → S i ≃ₜ T i :=
    Fin.cases disk (Fin.cases ann (fun i : Fin 1 =>
      show S i.succ.succ ≃ₜ T i.succ.succ from Homeomorph.refl _))
  have hClosed {U : Set ℂ} (h : IsClosed U) (i : Fin 3) : IsClosed (R U i) := by
    fin_cases i
    · exact h
    · exact (isClosed_disk_image O).sdiff isOpen_interior
    · exact isOpen_interior.isClosed_compl
  have hCover {U : Set ℂ} (h : U ⊆ interior C) : (⋃ i, R U i) = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ho : x ∈ interior C
    · by_cases hu : x ∈ U
      · exact mem_iUnion.mpr ⟨0,hu⟩
      · exact mem_iUnion.mpr ⟨1,⟨interior_subset ho,fun hu' => hu (interior_subset hu')⟩⟩
    · exact mem_iUnion.mpr ⟨2,ho⟩
  have h01 (x : ℂ) (hx : x ∈ S 0) (hy : x ∈ S 1) :
      (e 0 ⟨x,hx⟩ : ℂ) = (e 1 ⟨x,hy⟩ : ℂ) := by
    obtain ⟨z,rfl⟩ := trace_of_closed_disk_boundary D hx hy.2
    exact (hDisk z).trans (hInner z).symm
  have h02 (x : ℂ) (hx : x ∈ S 0) (hy : x ∈ S 2) : False :=
    hy (hD hx)
  have h12 (x : ℂ) (hx : x ∈ S 1) (hy : x ∈ S 2) :
      (e 1 ⟨x,hx⟩ : ℂ) = (e 2 ⟨x,hy⟩ : ℂ) := by
    obtain ⟨z,rfl⟩ := trace_of_closed_disk_boundary O hx.1 hy
    exact hOuter z
  have g01 (y : ℂ) (hy : y ∈ T 0) (hz : y ∈ T 1) :
      ((e 0).symm ⟨y,hy⟩ : ℂ) = ((e 1).symm ⟨y,hz⟩ : ℂ) := by
    obtain ⟨z,rfl⟩ := trace_of_closed_disk_boundary E hy hz.2
    let w := ρ.symm z
    have hh : ρ w = z := ρ.apply_symm_apply z
    have hf : (e 0 ⟨f.circleMap w,circle_point_mem_disk D w⟩ : ℂ) = g.circleMap z :=
      hh ▸ hDisk w
    have hg : (e 1 ⟨f.circleMap w,circle_inner_mem_annulus D O hD w⟩ : ℂ) = g.circleMap z :=
      hh ▸ hInner w
    have f0 : (e 0).symm ⟨g.circleMap z,hy⟩ = ⟨f.circleMap w,circle_point_mem_disk D w⟩ :=
      (e 0).symm_apply_eq.mpr (Subtype.ext hf.symm)
    have f1 : (e 1).symm ⟨g.circleMap z,hz⟩ = ⟨f.circleMap w,circle_inner_mem_annulus D O hD w⟩ :=
      (e 1).symm_apply_eq.mpr (Subtype.ext hg.symm)
    rw [f0,f1]
  have g02 (y : ℂ) (hy : y ∈ T 0) (hz : y ∈ T 2) : False :=
    hz (hE hy)
  have g12 (y : ℂ) (hy : y ∈ T 1) (hz : y ∈ T 2) :
      ((e 1).symm ⟨y,hy⟩ : ℂ) = ((e 2).symm ⟨y,hz⟩ : ℂ) := by
    obtain ⟨z,rfl⟩ := trace_of_closed_disk_boundary O hy.1 hz
    have h : (e 1).symm ⟨o.circleMap z,hy⟩ =
        ⟨o.circleMap z,circle_outer_mem_annulus D O hD z⟩ :=
      (e 1).symm_apply_eq.mpr (Subtype.ext (hOuter z).symm)
    rw [h]
    rfl
  have hForward (i j : Fin 3) (x : ℂ) (hi : x ∈ S i) (hj : x ∈ S j) :
      (e i ⟨x,hi⟩ : ℂ) = (e j ⟨x,hj⟩ : ℂ) := by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact h01 x hi hj | exact (h01 x hj hi).symm |
      exact h12 x hi hj | exact (h12 x hj hi).symm |
      exact (h02 x hi hj).elim | exact (h02 x hj hi).elim
  have hReverse (i j : Fin 3) (y : ℂ) (hi : y ∈ T i) (hj : y ∈ T j) :
      ((e i).symm ⟨y,hi⟩ : ℂ) = ((e j).symm ⟨y,hj⟩ : ℂ) := by
    fin_cases i <;> fin_cases j
    all_goals first | rfl | exact g01 y hi hj | exact (g01 y hj hi).symm |
      exact g12 y hi hj | exact (g12 y hj hi).symm |
      exact (g02 y hi hj).elim | exact (g02 y hj hi).elim
  obtain ⟨H,hH⟩ := glue_closed_homeomorphs S T (hClosed (isClosed_disk_image D))
    (hClosed (isClosed_disk_image E)) (hCover hD) (hCover hE) e hForward hReverse
  refine ⟨H,ρ,fun x hx => hH 2 ⟨x,hx⟩,?_,fun z => ?_⟩
  · ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      rw [show H x = (disk ⟨x,hx⟩ : ℂ) from hH 0 ⟨x,hx⟩]
      exact (disk ⟨x,hx⟩).property
    · intro hy
      let x := disk.symm ⟨y,hy⟩
      refine ⟨x.val,x.property,?_⟩
      exact (hH 0 x).trans (congrArg Subtype.val (disk.apply_symm_apply ⟨y,hy⟩))
  · exact (hH 0 ⟨f.circleMap z,circle_point_mem_disk D z⟩).trans (hDisk z)

end WP.Topology.PlanarRelativeJordanChange
