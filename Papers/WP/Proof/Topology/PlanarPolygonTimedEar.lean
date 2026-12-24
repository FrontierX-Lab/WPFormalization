import Math.Analysis.PolygonEarMotion
import Math.Analysis.RoundedSecantArc
import Papers.WP.Proof.Topology.PlanarPolygonLabelledEar

/-! Safe affine vertex schedules from the original timed polygon arc to its base chord. -/

section

/-! The timed complex-plane arc covers exactly the designated original
polygon edges in the planar Jordan geometry. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- Use the literal real and imaginary coordinates as the Euclidean
coordinates of the planar Jordan proof. -/
def complexToPolygonPlane : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans
    ({ toFun := fun p : ℝ × ℝ => Plane.mk p.1 p.2
       invFun := fun z : Plane => (z 0, z 1)
       left_inv := fun _ => rfl
       right_inv := by intro z; ext i; fin_cases i <;> rfl
       map_add' := by intro x y; ext i; fin_cases i <;> rfl
       map_smul' := by intro c x; ext i; fin_cases i <;> rfl } : (ℝ×ℝ) ≃ₗ[ℝ] Plane).toContinuousLinearEquiv

theorem complexToPolygonPlane_det (u v : ℂ) :
    Plane.det (complexToPolygonPlane u) (complexToPolygonPlane v) = cornerDet u v := rfl

/-- Enumerate original vertices starting just after the designated base
edge, in its forward cyclic orientation. -/
def PolygonWithBase.orderedVertex (P : PolygonWithBase) (j : ℕ) : Plane :=
  P.polygon.vertex (P.base+1+(j : ZMod (P.size+3)))

theorem PolygonWithBase.ordered_edge (P : PolygonWithBase) (j : ℕ) :
    P.polygon.edge (P.base+1+(j : ZMod (P.size+3))) =
      segment ℝ (P.orderedVertex j) (P.orderedVertex (j+1)) := by
  rw [ClosedPolygon.edge]
  have hCast : ((j+1 : ℕ) : ZMod (P.size+3)) = (j : ZMod (P.size+3))+1 := by exact Nat.cast_succ _
  simp only [PolygonWithBase.orderedVertex,hCast,add_assoc]

/-- One affine parameter cell covers its exact planar segment, with
the original endpoints retained. -/
theorem complex_affine_arc_cell_image
    (p : ℝ → ℂ) (u v : Plane) {a b : ℝ} (hab : a < b)
    (hP : ∀ x ∈ Icc a b,
      complexToPolygonPlane (p x) = AffineMap.lineMap u v ((x-a)/(b-a))) :
    (complexToPolygonPlane ∘ p) '' Icc a b = segment ℝ u v := by
  rw [segment_eq_image_lineMap]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_pos.mpr hab).le,
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hx.2 _)⟩,(hP x hx).symm⟩
  · rintro ⟨s,hs,rfl⟩
    let x := a+(b-a)*s
    have hx : x ∈ Icc a b := by
      constructor
      · exact le_add_of_nonneg_right (mul_nonneg (sub_pos.mpr hab).le hs.1)
      · dsimp [x]
        linarith [mul_le_mul_of_nonneg_left hs.2 (sub_pos.mpr hab).le]
    have hArg : (x-a)/(b-a)=s := by
      have he : x-a = s*(b-a) := by dsimp only [x]; ring
      rw [he,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hab.ne')]
    refine ⟨x,hx,?_⟩
    change complexToPolygonPlane (p x) = _
    rw [hP x hx,hArg]

/-- Exact original affine formulas imply that the whole timed arc lies
in the original polygon carrier. -/
theorem ordered_affine_arc_in_polygon_carrier
    (P : PolygonWithBase) (τ : ℕ → ℝ) (hτ : StrictMono τ) (p : ℝ → ℂ)
    (hCell : ∀ i < P.size+2, ∀ x ∈ Icc (τ i) (τ (i+1)),
      complexToPolygonPlane (p x) =
        AffineMap.lineMap (P.orderedVertex i) (P.orderedVertex (i+1)) ((x-τ i)/(τ (i+1)-τ i))) :
    MapsTo (complexToPolygonPlane ∘ p) (Icc (τ 0) (τ (P.size+2))) P.polygon.carrier := by
  intro x hx
  obtain ⟨i,hi,hx'⟩ := exists_cell_of_finite_parameter_partition τ (P.size+2) (by omega) x hx
  have h := complex_affine_arc_cell_image p (P.orderedVertex i) (P.orderedVertex (i+1))
    (hτ (Nat.lt_succ_self i)) (hCell i hi)
  rw [← P.ordered_edge i] at h
  exact mem_iUnion.mpr ⟨_,h ▸ mem_image_of_mem _ hx'⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! Realize a labelled ear removal on the literal old fine time cells,
retaining all other parameter positions. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem complex_affine_from_ordered_polygon_cell
    (P : PolygonWithBase) (τ : ℕ → ℝ) (p : ℝ → ℂ)
    (hCell : ∀ i < P.size+2, ∀ x ∈ Icc (τ i) (τ (i+1)),
      complexToPolygonPlane (p x) =
        AffineMap.lineMap (P.orderedVertex i) (P.orderedVertex (i+1)) ((x-τ i)/(τ (i+1)-τ i)))
    (i : ℕ) (hi : i < P.size+2) (x : ℝ) (hx : x ∈ Icc (τ i) (τ (i+1))) :
    p x = AffineMap.lineMap (complexToPolygonPlane.symm (P.orderedVertex i))
      (complexToPolygonPlane.symm (P.orderedVertex (i+1))) ((x-τ i)/(τ (i+1)-τ i)) := by
  apply complexToPolygonPlane.injective
  rw [hCell i hi x hx,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module]
  simp only [map_add,map_smul,ContinuousLinearEquiv.apply_symm_apply]

private theorem complex_polygon_cell_endpoint
    (P : PolygonWithBase) (τ : ℕ → ℝ) (hτ : StrictMono τ) (p : ℝ → ℂ)
    (hCell : ∀ i < P.size+2, ∀ x ∈ Icc (τ i) (τ (i+1)),
      complexToPolygonPlane (p x) =
        AffineMap.lineMap (P.orderedVertex i) (P.orderedVertex (i+1)) ((x-τ i)/(τ (i+1)-τ i)))
    (i : ℕ) (hi : i ≤ P.size+2) :
    complexToPolygonPlane (p (τ i)) = P.orderedVertex i := by
  by_cases h : i < P.size+2
  · rw [hCell i h (τ i) ⟨le_rfl,(hτ (Nat.lt_succ_self i)).le⟩,
      sub_self,zero_div,AffineMap.lineMap_apply_zero]
  have he : i = (P.size+1)+1 := by omega
  rw [he,hCell (P.size+1) (by omega) _ ⟨(hτ (Nat.lt_succ_self _)).le,le_rfl⟩,
    div_self (sub_ne_zero.mpr (hτ (Nat.lt_succ_self _)).ne'),AffineMap.lineMap_apply_one]

private theorem complexPolygonPlane_image_convexHull (p q r : ℂ) :
    complexToPolygonPlane '' convexHull ℝ ({p,q,r} : Set ℂ) =
      convexHull ℝ ({complexToPolygonPlane p,complexToPolygonPlane q,complexToPolygonPlane r} : Set Plane) := by
  change complexToPolygonPlane.toLinearEquiv.toLinearMap '' convexHull ℝ ({p,q,r} : Set ℂ) = _
  rw [LinearMap.image_convexHull]
  simp

/-- A clean labelled ear removal changes the literal fine breakpoints
by one affine phase motion, and gives the exact next active polygon
on the surviving old parameter values. -/
theorem exists_timed_polygon_ear_step
    (P Q : PolygonWithBase) (hPeel : P.peel Q)
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (A : ℕ → ℕ) (hA : StrictMono A)
    (hLast : A (P.size+2) ≤ n+1)
    (p : ℝ → ℂ) (hp : Continuous p)
    (hInj : InjOn p (Icc (t 0) (t (n+1))))
    (hFine : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
      p x = AffineMap.lineMap (p (t i)) (p (t (i+1))) ((x-t i)/(t (i+1)-t i)))
    (hCell : ∀ i < P.size+2, ∀ x ∈ Icc (t (A i)) (t (A (i+1))),
      complexToPolygonPlane (p x) = AffineMap.lineMap (P.orderedVertex i) (P.orderedVertex (i+1))
        ((x-t (A i))/(t (A (i+1))-t (A i))))
    (hOutside : ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t (A 0)) (t (A (P.size+2))) →
      complexToPolygonPlane (p x) ∉ closure (inside P.polygon.carrier)) :
    ∃ (k : ℕ) (F : ℝ×ℝ → ℂ), 0 < k ∧ k ≤ P.size+1 ∧ Continuous F ∧
      (∀ x, F (0,x) = p x) ∧
      (∀ s x, F (s,x) = AffineMap.lineMap (p x) (F (1,x)) s) ∧
      (∀ s x, x ∉ Ioo (t (A 0)) (t (A (P.size+2))) → F (s,x) = p x) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun x => F (s,x)) (Icc (t 0) (t (n+1)))) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (t (A 0)) (t (A (P.size+2))),
        complexToPolygonPlane (F (s,x)) ∈ closure (inside P.polygon.carrier)) ∧
      (∀ i ≤ n, ∀ s x, x ∈ Icc (t i) (t (i+1)) →
        F (s,x) = AffineMap.lineMap (F (s,t i)) (F (s,t (i+1))) ((x-t i)/(t (i+1)-t i))) ∧
      let B := A ∘ omitPolygonKnot k
      B 0 = A 0 ∧ B (Q.size+2) = A (P.size+2) ∧
      (∀ i < Q.size+2, ∀ x ∈ Icc (t (B i)) (t (B (i+1))),
        complexToPolygonPlane (F (1,x)) = AffineMap.lineMap (Q.orderedVertex i) (Q.orderedVertex (i+1))
          ((x-t (B i))/(t (B (i+1))-t (B i)))) ∧
      ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t (B 0)) (t (B (Q.size+2))) →
        complexToPolygonPlane (F (1,x)) ∉ closure (inside Q.polygon.carrier) := by
  classical
  obtain ⟨m,P',base⟩ := P
  obtain ⟨r,Q',childBase⟩ := Q
  obtain ⟨hSize,tip,hTip₀,hTip₁,hLabels,hRange,hB₀,hB₁,hD,hSub,hKSub,hCleanPoly⟩ := hPeel
  change m = r+1 at hSize
  subst m
  let P : PolygonWithBase := ⟨r+1,P',base⟩
  let Q : PolygonWithBase := ⟨r,Q',childBase⟩
  let τ := t ∘ A
  have hτ : StrictMono τ := ht.comp hA
  have hBase : tip+1+(childBase.val : ZMod (r+1+3)) = base :=
    P'.vertex_inj ((hLabels childBase).symm.trans hB₀)
  let k := (tip-(base+1)).val
  have hk (i : ℕ) (hi : i < r+3) := labelled_ear_removal_linear_order r base tip childBase hTip₀ hTip₁ hBase i hi
  obtain ⟨hk₁,hk₂,_⟩ := hk 0 (by omega)
  have hTip : base+1+(k : ZMod (r+1+3)) = tip := by
    rw [show (k : ZMod (r+1+3)) = tip-(base+1) from ZMod.natCast_zmod_val _]
    abel
  have hPred : base+1+((k-1 : ℕ) : ZMod (r+1+3)) = tip-1 := by
    rw [Nat.cast_sub hk₁,Nat.cast_one,←add_sub_assoc,hTip]
  have hSucc : base+1+((k+1 : ℕ) : ZMod (r+1+3)) = tip+1 := by
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,hTip]
  have hPord₀ : P.orderedVertex (k-1) = P'.vertex (tip-1) := congrArg P'.vertex hPred
  have hPord₁ : P.orderedVertex k = P'.vertex tip := congrArg P'.vertex hTip
  have hPord₂ : P.orderedVertex (k+1) = P'.vertex (tip+1) := congrArg P'.vertex hSucc
  have hTau (i : ℕ) (hi : i ≤ P.size+2) : τ i ∈ Icc (t 0) (t (n+1)) :=
    ⟨ht.monotone (Nat.zero_le _),ht.monotone ((hA.monotone hi).trans hLast)⟩
  have hFin : k-1+1 = k := Nat.sub_add_cancel hk₁
  let a := τ (k-1)
  let b := τ k
  let c := τ (k+1)
  let e := complexToPolygonPlane
  have hABtime : a < b := hτ (show k-1<k by omega)
  have hBCtime : b < c := hτ (Nat.lt_succ_self _)
  have hEndtime : c ≤ τ (P.size+2) := hτ.monotone (show k+1 ≤ r+1+2 by omega)
  have hV₀ : e (p a) = P'.vertex (tip-1) :=
    (complex_polygon_cell_endpoint P τ hτ p hCell _ (by dsimp [P]; omega)).trans hPord₀
  have hV₁ : e (p b) = P'.vertex tip :=
    (complex_polygon_cell_endpoint P τ hτ p hCell _ (by dsimp [P]; omega)).trans hPord₁
  have hV₂ : e (p c) = P'.vertex (tip+1) :=
    (complex_polygon_cell_endpoint P τ hτ p hCell _ (by dsimp [P]; omega)).trans hPord₂
  have hNondeg : cornerDet ((b-a)⁻¹ • (p b-p a)) ((c-b)⁻¹ • (p c-p b)) ≠ 0 := by
    rw [←complexToPolygonPlane_det]
    change Plane.det (e _) (e _) ≠ 0
    rw [map_smul,map_smul,map_sub,map_sub,hV₀,hV₁,hV₂,Plane.det_smul_left,Plane.det_smul_right]
    have hAB : 0 < b-a := sub_pos.mpr (hABtime)
    have hBC : 0 < c-b := sub_pos.mpr hBCtime
    refine mul_ne_zero (inv_ne_zero hAB.ne') (mul_ne_zero (inv_ne_zero hBC.ne') ?_)
    rw [←neg_sub,←neg_one_smul ℝ,Plane.det_smul_left]
    exact mul_ne_zero (by norm_num) (P'.corner tip)
  let T := convexHull ℝ ({p a,p b,p c} : Set ℂ)
  let K := convexHull ℝ ({P'.vertex (tip-1),P'.vertex tip,P'.vertex (tip+1)} : Set Plane)
  have hTK : e '' T = K := by
    change complexToPolygonPlane '' convexHull ℝ ({p a,p b,p c} : Set ℂ) = K
    rw [complexPolygonPlane_image_convexHull]
    change convexHull ℝ ({e (p a),e (p b),e (p c)} : Set Plane) = K
    rw [hV₀,hV₁,hV₂]

  have hLeft : ∀ x ∈ Icc a b,
      e (p x) = AffineMap.lineMap (P'.vertex (tip-1)) (P'.vertex tip) ((x-a)/(b-a)) := by
    have hAux := hCell (k-1) (by dsimp [P]; omega)
    rw [hFin,hPord₀,hPord₁] at hAux
    exact hAux
  have hRight : ∀ x ∈ Icc b c,
      e (p x) = AffineMap.lineMap (P'.vertex tip) (P'.vertex (tip+1)) ((x-b)/(c-b)) := by
    have hAux := hCell k (by dsimp [P]; omega)
    rw [hPord₁,hPord₂] at hAux
    exact hAux
  have hLeftImage : (e ∘ p) '' Icc a b = P'.edge (tip-1) := by
    rw [complex_affine_arc_cell_image p _ _ (hABtime) hLeft,
      ClosedPolygon.edge,sub_add_cancel]
  have hRightImage : (e ∘ p) '' Icc b c = P'.edge tip := by
    rw [complex_affine_arc_cell_image p _ _ (hτ (Nat.lt_succ_self _)) hRight]
    rfl
  have hClean (x : ℝ) (hx : x ∈ Icc (t 0) (t (n+1))) (hx' : x ∉ Icc a c) : p x ∉ T := by
    intro h
    have hK : e (p x) ∈ K := hTK ▸ mem_image_of_mem e h
    by_cases hI : x ∈ Icc (τ 0) (τ (P.size+2))
    · have hCarrier := ordered_affine_arc_in_polygon_carrier P τ hτ p hCell hI
      have hv := hCleanPoly ⟨hCarrier,hK⟩
      have hArc : e (p x) ∈ (e ∘ p) '' Icc a c := by
        rcases hv with h | h
        · exact image_mono (Icc_subset_Icc le_rfl hBCtime.le) (hLeftImage.symm ▸ h)
        · exact image_mono (Icc_subset_Icc (hABtime).le le_rfl) (hRightImage.symm ▸ h)
      obtain ⟨y,hy,he⟩ := hArc
      have hY : y ∈ Icc (t 0) (t (n+1)) := ⟨(hTau _ (by dsimp [P]; omega)).1.trans hy.1,
        hy.2.trans (hTau _ (by dsimp [P]; omega)).2⟩
      exact hx' ((hInj hY hx (e.injective he)) ▸ hy)
    · exact hOutside x hx hI (hKSub hK)
  have hActLeft (x : ℝ) (hx : x ∈ Icc a b) :
      p x = AffineMap.lineMap (p a) (p b) ((x-a)/(b-a)) := by
    apply e.injective
    rw [hLeft x hx,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hV₀,hV₁]
  have hActRight (x : ℝ) (hx : x ∈ Icc b c) :
      p x = AffineMap.lineMap (p b) (p c) ((x-b)/(c-b)) := by
    apply e.injective
    rw [hRight x hx,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hV₁,hV₂]
  obtain ⟨F,hF,hF₀,hOff,hIn,hTrack,hFin,hInterp,hFCells⟩ :=
    exists_clean_ear_motion_affine_on_original_fine_cells t ht n (A (k-1)) (A k) (A (k+1))
      (hA (by omega)) (hA (Nat.lt_succ_self _))
      ((hA.monotone (by dsimp [P]; omega)).trans hLast)
      p hp hInj hFine hActLeft hActRight hNondeg hClean
  let B := A ∘ omitPolygonKnot k
  have hBleft : B 0 = A 0 := by simp [B,omitPolygonKnot,show 0<k by omega]
  have hBright : B (Q.size+2) = A (P.size+2) := by
    change A (omitPolygonKnot k (r+2)) = A (r+1+2)
    rw [show r+1+2=r+2+1 by omega]
    simp [omitPolygonKnot,show ¬r+2<k by omega]
  have hSafe (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (x : ℝ)
      (hx : x ∈ Icc (τ 0) (τ (P.size+2))) :
      e (F (s,x)) ∈ closure (inside P'.carrier) := by
    by_cases h : x ∈ Icc a c
    · apply hKSub
      change e (F (s,x)) ∈ K
      rw [←hTK]
      exact mem_image_of_mem e (hTrack s hs h)
    have hx' : x ∉ Ioo a c := fun he => h (Ioo_subset_Icc_self he)
    rw [hOff s x hx']
    have H : e (p x) ∈ P'.carrier := ordered_affine_arc_in_polygon_carrier P τ hτ p hCell hx
    rw [←P'.isSeparating_carrier.frontier_inside] at H
    exact H.1
  have hOrder (i : ℕ) (hi : i ≤ Q.size+2) :
      Q.orderedVertex i = P.orderedVertex (omitPolygonKnot k i) := by
    obtain ⟨_,_,h⟩ := hk i (by dsimp [Q] at hi; omega)
    change Q'.vertex (childBase+1+(i : ZMod (r+3))) =
      P'.vertex (base+1+(omitPolygonKnot k i : ZMod (r+1+3)))
    rw [hLabels,h]
    rfl
  obtain ⟨_,hAt,hAfter⟩ := affine_arc_after_deleting_interior_knot τ hτ (P.size+1) k (by omega) hk₂
    p (fun x => F (1,x))
    (fun i hi => by
      have hh : i < P.size+2 := by omega
      have hC := complex_affine_from_ordered_polygon_cell P τ p hCell i hh
      have h0 := complex_polygon_cell_endpoint P τ hτ p hCell i (by omega)
      have h1 := complex_polygon_cell_endpoint P τ hτ p hCell (i+1) (by omega)
      rw [←h0,←h1,e.symm_apply_apply,e.symm_apply_apply] at hC
      exact hC) (hOff 1) hFin
  refine ⟨k,F,by omega,hk₂,hF,hF₀,hInterp,?_,hIn,hSafe,hFCells,hBleft,hBright,?_,?_⟩
  · intro s x hx
    apply hOff s x
    exact fun he => hx ⟨(hτ.monotone (Nat.zero_le _)).trans_lt he.1,
      he.2.trans_le hEndtime⟩
  · intro i hi x hx
    change i < Q.size+2 at hi
    change e (F (1,x)) = AffineMap.lineMap (Q.orderedVertex i) (Q.orderedVertex (i+1)) ((x-t (B i))/(t (B (i+1))-t (B i)))
    have hN : i < P.size+1 := by dsimp [P,Q] at *; omega
    rw [hAfter i hN x hx,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,
      hAt i (by omega),hAt (i+1) (by omega)]
    have h0 := complex_polygon_cell_endpoint P τ hτ p hCell (omitPolygonKnot k i) (by
      dsimp [omitPolygonKnot,P,Q] at *; split <;> omega)
    have h1 := complex_polygon_cell_endpoint P τ hτ p hCell (omitPolygonKnot k (i+1)) (by
      dsimp [omitPolygonKnot,P,Q] at *; split <;> omega)
    rw [hOrder i (by omega),hOrder (i+1) (by omega),AffineMap.lineMap_apply_module]
    exact congrArg₂ (·+·) (congrArg (fun z : Plane => (1-(x-t (B i))/(t (B (i+1))-t (B i))) • z) h0)
      (congrArg (fun z : Plane => ((x-t (B i))/(t (B (i+1))-t (B i))) • z) h1)
  · intro x hx hx'
    change x ∉ Icc (t (B 0)) (t (B (Q.size+2))) at hx'
    rw [hBleft,hBright] at hx'
    have hOff' : x ∉ Ioo a c := fun he => hx' ⟨(hτ.monotone (Nat.zero_le _)).trans he.1.le,
      he.2.le.trans hEndtime⟩
    rw [hOff 1 x hOff']
    exact fun h => hOutside x hx hx' (closure_mono hSub h)


end WP.Spectral.RelativeGeodesic

end

section

/-! Bind every exact labelled ear in a finite reduction to the same
original fine partition and to one common support region. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- An embedded polyline with a polygon traced by its consecutive active
cells and with its complementary trace outside the closed polygon. -/
structure TimedPolygonArc (t : ℕ → ℝ) (n : ℕ) (P : PolygonWithBase) where
  slots : ℕ → ℕ
  strictSlots : StrictMono slots
  lastSlot : slots (P.size+2) ≤ n+1
  arc : ℝ → ℂ
  continuousArc : Continuous arc
  injectiveArc : InjOn arc (Icc (t 0) (t (n+1)))
  fineCell : ∀ i ≤ n, ∀ x ∈ Icc (t i) (t (i+1)),
    arc x = AffineMap.lineMap (arc (t i)) (arc (t (i+1))) ((x-t i)/(t (i+1)-t i))
  activeCell : ∀ i < P.size+2, ∀ x ∈ Icc (t (slots i)) (t (slots (i+1))),
    complexToPolygonPlane (arc x) = AffineMap.lineMap (P.orderedVertex i) (P.orderedVertex (i+1))
      ((x-t (slots i))/(t (slots (i+1))-t (slots i)))
  outside : ∀ x ∈ Icc (t 0) (t (n+1)), x ∉ Icc (t (slots 0)) (t (slots (P.size+2))) →
    complexToPolygonPlane (arc x) ∉ closure (inside P.polygon.carrier)

/-- A finite sequence of affine vertex motions on the original fine grid.
The first and last arcs and the common compatible support are explicit. -/
structure FiniteSafeVertexTrack (t : ℕ → ℝ) (n : ℕ) (U : Set ℂ) (a b : ℝ) (p q : ℝ → ℂ) where
  steps : ℕ
  arcs : ℕ → ℝ → ℂ
  start : arcs 0 = p
  finish : arcs steps = q
  fixed : ∀ i ≤ steps, EqOn (arcs i) p (Ioo a b)ᶜ
  safe : ∀ i < steps, ∀ s ∈ Icc (0 : ℝ) 1,
    ∃ g : ℝ → ℂ, InjOn g (Icc (t 0) (t (n+1))) ∧ MapsTo g (Icc (t 0) (t (n+1))) U ∧
      ∀ j ≤ n, ∀ x ∈ Icc (t j) (t (j+1)), g x = AffineMap.lineMap
        (AffineMap.lineMap (arcs i (t j)) (arcs (i+1) (t j)) s)
        (AffineMap.lineMap (arcs i (t (j+1))) (arcs (i+1) (t (j+1))) s)
        ((x-t j)/(t (j+1)-t j))

/-- A finite chain of clean geometric ears gives one exact finite
phase track on the literal initial fine time grid in the common sheet. -/
theorem exists_finite_timed_polygon_ear_track
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (U : Set ℂ) (P Q : PolygonWithBase)
    (hChain : Relation.ReflTransGen PolygonWithBase.peel P Q)
    (PArc : TimedPolygonArc t n P)
    (hArc : MapsTo PArc.arc (Icc (t 0) (t (n+1))) U)
    (hU : closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U) :
    ∃ QArc : TimedPolygonArc t n Q,
      QArc.slots 0 = PArc.slots 0 ∧
      QArc.slots (Q.size+2) = PArc.slots (P.size+2) ∧
      MapsTo QArc.arc (Icc (t 0) (t (n+1))) U ∧
      Nonempty (FiniteSafeVertexTrack t n U (t (PArc.slots 0)) (t (PArc.slots (P.size+2))) PArc.arc QArc.arc) := by
  induction hChain using Relation.ReflTransGen.head_induction_on with
  | refl =>
    exact ⟨PArc,rfl,rfl,hArc,⟨⟨0,fun _ => PArc.arc,rfl,rfl,fun _ _ _ _ => rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim⟩⟩⟩
  | @head P R hPeel _ ih =>
    obtain ⟨k,F,hk₀,hk₁,hF,hStart,hLine,hOff,hInj,hIn,hFine,hFirst,hLast,hCell,hOutside⟩ :=
      exists_timed_polygon_ear_step P R hPeel t ht n PArc.slots PArc.strictSlots PArc.lastSlot
        PArc.arc PArc.continuousArc PArc.injectiveArc PArc.fineCell PArc.activeCell PArc.outside
    let B := PArc.slots ∘ omitPolygonKnot k
    change B 0 = PArc.slots 0 at hFirst
    change B (R.size+2) = PArc.slots (P.size+2) at hLast
    have hOne : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
    let RArc : TimedPolygonArc t n R :=
      ⟨B,PArc.strictSlots.comp (strictMono_omitPolygonKnot k),by rw [hLast]; exact PArc.lastSlot,
        fun x => F (1,x),hF.comp (continuous_const.prodMk continuous_id),hInj 1 hOne,
        fun j hj x hx => hFine j hj 1 x hx,hCell,hOutside⟩
    have hSafeF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
        MapsTo (fun x => F (s,x)) (Icc (t 0) (t (n+1))) U := by
      intro x hx
      change F (s,x) ∈ U
      by_cases h : x ∈ Icc (t (PArc.slots 0)) (t (PArc.slots (P.size+2)))
      · obtain ⟨y,hy,hEq⟩ := hU (hIn s hs x h)
        exact (complexToPolygonPlane.injective hEq) ▸ hy
      rw [hOff s x (fun hh => h (Ioo_subset_Icc_self hh))]
      exact hArc hx
    have hR : closure (inside R.polygon.carrier) ⊆ complexToPolygonPlane '' U := by
      obtain ⟨_,_,_,_,_,_,_,_,_,hSub,_⟩ := hPeel
      exact (closure_mono hSub).trans hU
    obtain ⟨QArc,hQ₀,hQ₁,hQU,⟨A⟩⟩ := ih RArc (hSafeF 1 hOne) hR
    let arc : ℕ → ℝ → ℂ
      | 0 => PArc.arc
      | i+1 => A.arcs i
    refine ⟨QArc,hQ₀.trans hFirst,hQ₁.trans hLast,hQU,
      ⟨⟨A.steps+1,arc,rfl,A.finish,?_,?_⟩⟩⟩
    · intro i hi x hx
      cases i with
      | zero => rfl
      | succ i =>
        have hx' : x ∈ (Ioo (t (RArc.slots 0)) (t (RArc.slots (R.size+2))))ᶜ := by
          change x ∉ Ioo (t (B 0)) (t (B (R.size+2)))
          rwa [hFirst,hLast]
        exact (A.fixed i (by omega) hx').trans (hOff 1 x hx)
    · intro i hi s hs
      cases i with
      | zero =>
        refine ⟨fun x => F (s,x),hInj s hs,hSafeF s hs,?_⟩
        intro j hj x hx
        change F (s,x) = AffineMap.lineMap
          (AffineMap.lineMap (PArc.arc (t j)) (A.arcs 0 (t j)) s)
          (AffineMap.lineMap (PArc.arc (t (j+1))) (A.arcs 0 (t (j+1))) s) _
        rw [A.start]
        exact (hFine j hj s x hx).trans
          (congrArg₂ (fun a b => AffineMap.lineMap a b _) (hLine s (t j)) (hLine s (t (j+1))))
      | succ i => exact A.safe i (by omega) s hs


end WP.Spectral.RelativeGeodesic

end

section

/-! The last triangle contracts to its literal directed base in the
same original time grid as every previous ear. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

private theorem terminal_triangle_index_cases (i : ZMod (0+3)) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have hi := ZMod.natCast_zmod_val i
  have h := ZMod.val_lt i
  change i.val < 3 at h
  have he : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
  rcases he with he | he | he
  · exact Or.inl (by simpa [he] using hi.symm)
  · exact Or.inr (Or.inl (by simpa [he] using hi.symm))
  · exact Or.inr (Or.inr (by simpa [he] using hi.symm))

private theorem triangle_ordered_vertices (T : ClosedPolygon 0) (base : ZMod (0+3)) :
    range T.vertex = ({T.vertex (base+1),T.vertex (base+1+1),T.vertex base} : Set Plane) := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    rcases terminal_triangle_index_cases (i-(base+1)) with h | h | h
    · have h' : i=base+1 := by rw [sub_eq_zero] at h; exact h
      simp [h']
    · have h' : i=base+1+1 := by calc
        i = (i-(base+1))+(base+1) := (sub_add_cancel _ _).symm
        _ = base+1+1 := by rw [h]; abel
      simp [h']
    · have h' : i=base := by calc
        i = (i-(base+1))+(base+1) := (sub_add_cancel _ _).symm
        _ = base+(3 : ZMod (0+3)) := by rw [h]; ring
        _ = base := by rw [show (3 : ZMod (0+3)) = 0 from ZMod.natCast_self _,add_zero]
      simp [h']
  · simp only [mem_insert_iff,mem_singleton_iff,mem_range]
    rintro (h | h | h)
    · exact ⟨base+1,h.symm⟩
    · exact ⟨base+1+1,h.symm⟩
    · exact ⟨base,h.symm⟩

/-- The terminal clean triangle is flattened to the original base edge
in one polynomial vertex phase, keeping the original fine time cells. -/
theorem exists_timed_triangle_terminal_chord
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (U : Set ℂ)
    (T : ClosedPolygon 0) (base : ZMod (0+3))
    (PArc : TimedPolygonArc t n ⟨0,T,base⟩)
    (hArc : MapsTo PArc.arc (Icc (t 0) (t (n+1))) U)
    (hU : closure (inside T.carrier) ⊆ complexToPolygonPlane '' U) :
    let a := t (PArc.slots 0)
    let c := t (PArc.slots 2)
    ∃ q : ℝ → ℂ, ∃ A : FiniteSafeVertexTrack t n U a c PArc.arc q, A.steps = 1 ∧
      (∀ x ∈ Icc a c,
        q x = AffineMap.lineMap (PArc.arc a) (PArc.arc c) ((x-a)/(c-a))) ∧
      (∀ x, x ∉ Ioo a c → q x = PArc.arc x) := by
  let P : PolygonWithBase := ⟨0,T,base⟩
  let a := t (PArc.slots 0)
  let b := t (PArc.slots 1)
  let c := t (PArc.slots 2)
  let p := PArc.arc
  let e := complexToPolygonPlane
  have hab : a < b := ht (PArc.strictSlots Nat.zero_lt_one)
  have hbc : b < c := ht (PArc.strictSlots (by decide : 1 < 2))
  have hTw : base+1+(2 : ZMod (0+3)) = base := by
    calc _ = base+(3 : ZMod (0+3)) := by ring
      _ = base := by rw [show (3 : ZMod (0+3)) = 0 from ZMod.natCast_self _,add_zero]
  have hLeft (x : ℝ) (hx : x ∈ Icc a b) :
      e (p x) = AffineMap.lineMap (T.vertex (base+1)) (T.vertex (base+1+1)) ((x-a)/(b-a)) := by
    simpa only [PolygonWithBase.orderedVertex,Nat.zero_add,Nat.cast_zero,Nat.cast_one,add_zero] using
      PArc.activeCell 0 (by change 0 < 2; decide) x hx
  have hRight (x : ℝ) (hx : x ∈ Icc b c) :
      e (p x) = AffineMap.lineMap (T.vertex (base+1+1)) (T.vertex base) ((x-b)/(c-b)) := by
    have h := PArc.activeCell 1 (by change 1 < 2; decide) x hx
    change e (p x) = AffineMap.lineMap (T.vertex (base+1+1)) (T.vertex (base+1+2)) ((x-b)/(c-b)) at h
    rwa [hTw] at h
  have ha : e (p a) = T.vertex (base+1) := by
    rw [hLeft a ⟨le_rfl,hab.le⟩,sub_self,zero_div,AffineMap.lineMap_apply_zero]
  have hb : e (p b) = T.vertex (base+1+1) := by
    rw [hRight b ⟨le_rfl,hbc.le⟩,sub_self,zero_div,AffineMap.lineMap_apply_zero]
  have hc : e (p c) = T.vertex base := by
    rw [hRight c ⟨hbc.le,le_rfl⟩,div_self (sub_ne_zero.mpr hbc.ne'),AffineMap.lineMap_apply_one]
  have hNondeg : cornerDet ((b-a)⁻¹ • (p b-p a)) ((c-b)⁻¹ • (p c-p b)) ≠ 0 := by
    rw [←complexToPolygonPlane_det]
    change Plane.det (e _) (e _) ≠ 0
    rw [map_smul,map_smul,map_sub,map_sub,ha,hb,hc,Plane.det_smul_left,Plane.det_smul_right]
    refine mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hab.ne'))
      (mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hbc.ne')) ?_)
    have hPred : base+1+1-1 = base+1 := add_sub_cancel_right _ _
    have hSucc : base+1+1+1 = base := by rw [show base+1+1+1 = base+1+2 by ring,hTw]
    have H := T.corner (base+1+1)
    rw [hPred,hSucc] at H
    rw [←neg_sub,←neg_one_smul ℝ,Plane.det_smul_left]
    exact mul_ne_zero (by norm_num) H
  let K := convexHull ℝ ({p a,p b,p c} : Set ℂ)
  have hTK : e '' K = closure (inside T.carrier) := by
    obtain ⟨_,_,hK⟩ := closed_triangle_polygon_jordan_closure_eq_convexHull T
    rw [hK,triangle_ordered_vertices T base]
    change e.toLinearEquiv.toLinearMap '' convexHull ℝ ({p a,p b,p c} : Set ℂ) = _
    rw [LinearMap.image_convexHull]
    change convexHull ℝ (e '' ({p a,p b,p c} : Set ℂ)) = _
    rw [image_insert_eq,image_insert_eq,image_singleton,ha,hb,hc]
  have hClean (x : ℝ) (hx : x ∈ Icc (t 0) (t (n+1))) (hx' : x ∉ Icc a c) : p x ∉ K := by
    intro hp
    exact PArc.outside x hx hx' (hTK ▸ mem_image_of_mem e hp)
  have hLeft' (x : ℝ) (hx : x ∈ Icc a b) :
      p x = AffineMap.lineMap (p a) (p b) ((x-a)/(b-a)) := by
    apply e.injective
    rw [hLeft x hx,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,ha,hb]
  have hRight' (x : ℝ) (hx : x ∈ Icc b c) :
      p x = AffineMap.lineMap (p b) (p c) ((x-b)/(c-b)) := by
    apply e.injective
    rw [hRight x hx,AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,map_add,map_smul,map_smul,hb,hc]
  obtain ⟨F,_,hStart,hOff,hInj,hK,hChord,hLine,hFine⟩ :=
    exists_clean_ear_motion_affine_on_original_fine_cells t ht n (PArc.slots 0) (PArc.slots 1) (PArc.slots 2)
      (PArc.strictSlots Nat.zero_lt_one) (PArc.strictSlots (by decide : 1 < 2)) PArc.lastSlot
      p PArc.continuousArc PArc.injectiveArc PArc.fineCell hLeft' hRight' hNondeg hClean
  let q (x : ℝ) := F (1,x)
  have hSafeF (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      MapsTo (fun x => F (s,x)) (Icc (t 0) (t (n+1))) U := by
    intro x hx
    change F (s,x) ∈ U
    by_cases h : x ∈ Icc a c
    · have hMem : F (s,x) ∈ K := hK s hs h
      have hImage : e (F (s,x)) ∈ e '' K := mem_image_of_mem e hMem
      rw [hTK] at hImage
      obtain ⟨y,hy,hEq⟩ := hU hImage
      exact (e.injective hEq) ▸ hy
    rw [hOff s x (fun hh => h (Ioo_subset_Icc_self hh))]
    exact hArc hx
  let arcs : ℕ → ℝ → ℂ
    | 0 => p
    | _+1 => q
  let A : FiniteSafeVertexTrack t n U a c p q :=
    ⟨1,arcs,rfl,rfl,by
      intro i hi x hx
      interval_cases i
      · rfl
      · exact hOff 1 x hx,by
      intro i hi s hs
      have hi₀ : i=0 := by omega
      subst i
      refine ⟨fun x => F (s,x),hInj s hs,hSafeF s hs,?_⟩
      intro j hj x hx
      exact (hFine j hj s x hx).trans
        (congrArg₂ (fun a b => AffineMap.lineMap a b _) (hLine s (t j)) (hLine s (t (j+1))))⟩
  exact ⟨q,A,rfl,hChord,hOff 1⟩


end WP.Spectral.RelativeGeodesic

end

section

/-! A genuine full polygon ear schedule reaches the original directed
base chord and keeps all unreduced times on the same original grid. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000

open Function Set Schoenflies

namespace WP.Spectral.RelativeGeodesic

/-- This finite safe affine schedule ends on the original parameterized
base chord, and has a positive number of phases even for a triangle. -/
theorem exists_timed_polygon_base_chord
    (t : ℕ → ℝ) (ht : StrictMono t) (n : ℕ) (U : Set ℂ) (P : PolygonWithBase)
    (hGP : ClosedPolygon.AllTriplesNoncollinear P.polygon)
    (PArc : TimedPolygonArc t n P)
    (hArc : MapsTo PArc.arc (Icc (t 0) (t (n+1))) U)
    (hU : closure (inside P.polygon.carrier) ⊆ complexToPolygonPlane '' U) :
    let a := t (PArc.slots 0)
    let c := t (PArc.slots (P.size+2))
    ∃ q : ℝ → ℂ, ∃ A : FiniteSafeVertexTrack t n U a c PArc.arc q, 0 < A.steps ∧
      (∀ x ∈ Icc a c,
        q x = AffineMap.lineMap (PArc.arc a) (PArc.arc c) ((x-a)/(c-a))) ∧
      (∀ x, x ∉ Ioo a c → q x = PArc.arc x) := by
  obtain ⟨T,b,hChain,_,_⟩ :=
    exists_finite_labelled_polygon_ear_reduction P.size P.polygon hGP P.base
  let R : PolygonWithBase := ⟨0,T,b⟩
  obtain ⟨RArc,hFirst,hLast,hRArc,⟨A⟩⟩ :=
    exists_finite_timed_polygon_ear_track t ht n U P R hChain PArc hArc hU
  have hInside {X Y : PolygonWithBase} (h : Relation.ReflTransGen PolygonWithBase.peel X Y) :
      inside Y.polygon.carrier ⊆ inside X.polygon.carrier := by
    induction h with
    | refl => exact Subset.rfl
    | tail _ hStep ih =>
      obtain ⟨_,_,_,_,_,_,_,_,_,hSub,_⟩ := hStep
      exact hSub.trans ih
  have hCL : closure (inside T.carrier) ⊆ complexToPolygonPlane '' U :=
    (closure_mono (hInside hChain)).trans hU
  obtain ⟨q,B,hBpos,hChord,hOff⟩ := exists_timed_triangle_terminal_chord t ht n U T b RArc hRArc hCL
  change RArc.slots 2 = PArc.slots (P.size+2) at hLast
  have hEarly (x : ℝ) (hx : x ∉ Ioo (t (PArc.slots 0)) (t (PArc.slots (P.size+2)))) :
      RArc.arc x = PArc.arc x := by
    rw [←A.finish]
    exact A.fixed A.steps le_rfl hx
  let v (i : ℕ) := if i ≤ A.steps then A.arcs i else B.arcs (i-A.steps)
  have hv₁ (i : ℕ) (hi : i ≤ A.steps) : v i = A.arcs i := ite_eq_left hi
  have hv₂ (i : ℕ) (hi : A.steps ≤ i) : v i = B.arcs (i-A.steps) := by
    by_cases h : i ≤ A.steps
    · have hi' := le_antisymm h hi
      rw [hv₁ i h,hi',Nat.sub_self,A.finish,B.start]
    exact ite_eq_right h
  have hVlast : v (A.steps+B.steps) = q := by
    rw [hv₂ _ (by omega),Nat.add_sub_cancel_left,B.finish]
  have hV0 : v 0 = PArc.arc := (hv₁ 0 (Nat.zero_le _)).trans A.start
  let C : FiniteSafeVertexTrack t n U (t (PArc.slots 0)) (t (PArc.slots (P.size+2))) PArc.arc q :=
    ⟨A.steps+B.steps,v,hV0,hVlast,by
      intro i hi x hx
      by_cases h : i ≤ A.steps
      · rw [hv₁ i h]
        exact A.fixed i h hx
      rw [hv₂ i (by omega)]
      have hx' : x ∉ Ioo (t (RArc.slots 0)) (t (RArc.slots 2)) := by
        rwa [hFirst,hLast]
      exact (B.fixed _ (by omega) hx').trans (hEarly x hx),by
      intro i hi s hs
      by_cases h : i < A.steps
      · simpa only [hv₁ i h.le,hv₁ (i+1) (Nat.succ_le_of_lt h)] using A.safe i h s hs
      have h' : A.steps ≤ i := Nat.le_of_not_gt h
      have hi' : i-A.steps < B.steps := by omega
      have he : i+1-A.steps = (i-A.steps)+1 := by omega
      simpa only [hv₂ i h',hv₂ (i+1) (h'.trans (Nat.le_succ _)),he] using B.safe _ hi' s hs⟩
  refine ⟨q,C,by change 0 < A.steps+B.steps; omega,?_,?_⟩
  · intro x hx
    have h₀ : RArc.arc (t (RArc.slots 0)) = PArc.arc (t (RArc.slots 0)) := hEarly _ (by
      rw [hFirst]; exact fun he => he.1.false)
    have h₁ : RArc.arc (t (RArc.slots 2)) = PArc.arc (t (RArc.slots 2)) := hEarly _ (by
      rw [hLast]; exact fun he => he.2.false)
    have hx' : x ∈ Icc (t (RArc.slots 0)) (t (RArc.slots 2)) := by rwa [hFirst,hLast]
    have h := hChord x hx'
    rw [h₀,h₁,hFirst,hLast] at h
    exact h
  · intro x hx
    have hx' : x ∉ Ioo (t (RArc.slots 0)) (t (RArc.slots 2)) := by rwa [hFirst,hLast]
    exact (hOff x hx').trans (hEarly x hx)


end WP.Spectral.RelativeGeodesic

end
