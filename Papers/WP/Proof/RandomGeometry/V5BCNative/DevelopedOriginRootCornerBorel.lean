import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginRootCornerPeriod
import Papers.WP.Proof.RandomGeometry.V5BCNative.DevelopedOriginJointSection

/-! The original root-frame ideal-corner match can be tested measurably
in the same actual deck-word enumeration. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

open Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups
open WP.Geometry.HyperbolicGaussBonnet WP.Geometry.HyperbolicDirichlet

namespace WP.V5.Brownian.BC

open Common WP.V5.Brownian.BC.Geometry CodeCoordinates
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource

/-- In the original root frame, test a given actual deck word on a specified
atlas corner using its action on two finite sample points. -/
def finiteOriginRootCornerWordHit (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (v : Vertex (.inl t.val)) (j : Fin 3) (w : FreeGroup ℕ) : Prop :=
  let R := F.realize t
  let P := finiteOriginUnitFrame t R
  let c (z : ℍ) := P⁻¹ • (finiteOriginDeckWord w t •
    (R.geometry.atlas.chart v • (triangleCornerSL j • z)))
  let z₂ : ℍ := ⟨⟨0,2⟩,by norm_num⟩
  (c z₂).im = 2*(c UpperHalfPlane.I).im

theorem measurableSet_finiteOriginRootCornerWordHit {X : Type*} [MeasurableSpace X]
    (F : ClassicalFiniteGeometrySource) (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (v : ∀ x, Vertex (.inl (t x).val)) (hv : Measurable (fun x => (v x).val))
    (j : Fin 3) (w : FreeGroup ℕ) :
    MeasurableSet {x | finiteOriginRootCornerWordHit F (t x) (v x) j w} := by
  let : MeasurableSpace SL(2,ℝ) := borel SL(2,ℝ)
  let : BorelSpace SL(2,ℝ) := ⟨rfl⟩
  let P (x : X) := finiteOriginUnitFrame (t x) (F.realize (t x))
  let c (z : ℍ) (x : X) := (P x)⁻¹ • (finiteOriginDeckWord w (t x) •
    ((F.realize (t x)).geometry.atlas.chart (v x) • (triangleCornerSL j • z)))
  have hC (z : ℍ) : Measurable (c z) := by
    let e (x : X) : Code := .inl (t x).val
    have he : Measurable e := (measurable_inl.comp measurable_subtype_coe).comp ht
    have hZ := measurable_actual_developed_point_family e he
      (fun x => (F.realize (t x)).geometry.atlas) v hv (fun _ => triangleCornerSL j • z)
      measurable_const
    exact ((measurable_finiteOriginUnitFrame F).inv.comp ht).smul
      (((measurable_finiteOriginDeckWord w).comp ht).smul hZ)
  exact measurableSet_eq_fun (UpperHalfPlane.continuous_im.measurable.comp (hC ⟨⟨0,2⟩,by norm_num⟩))
    ((UpperHalfPlane.continuous_im.measurable.comp (hC UpperHalfPlane.I)).const_mul 2)

/-- The measurable two-point test means exactly that the chosen word's
original root deck lift sends the specified original ideal corner to infinity. -/
theorem finiteOriginRootCornerWordHit_iff_ideal (F : ClassicalFiniteGeometrySource)
    (t : StrictFiniteTree 0) (v : Vertex (.inl t.val)) (j : Fin 3) (w : FreeGroup ℕ)
    (d : (F.realize t).cusps.lift.group)
    (hd : (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) = finiteOriginDeckWord w t) :
    let R := F.realize t
    let P := finiteOriginUnitFrame t R
    let B := P⁻¹*(d:SL(2,ℝ))
    let G := finiteOriginKleinTileCorner t R (v,1)
    finiteOriginRootCornerWordHit F t v j w ↔
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (G j) = Complex.I := by
  intro R P B G
  let A := finiteOriginKleinChart t R v
  let C := B*A*triangleCornerSL j
  have hA := finiteOriginKleinChart_mk t R v
  have hAct (z : ℍ) : C • z = P⁻¹ •
      (finiteOriginDeckWord w t • (R.geometry.atlas.chart v • (triangleCornerSL j • z))) := by
    change ((P⁻¹*(d:SL(2,ℝ)))*A*triangleCornerSL j) • z = _
    rw [mul_smul,mul_smul,mul_smul,←mk_smul (d:SL(2,ℝ)),←mk_smul A,hd,hA]
  have hI : Complex.I ∈ closedBall (0:ℂ) 1 := by norm_num [mem_closedBall,dist_zero_right]
  have hC : kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C) Complex.I =
      kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B) (G j) := by
    dsimp only [C]
    rw [slKleinAction_mul_closed _ _ hI,triangleCornerSL_klein_I,
      slKleinAction_mul_closed _ _ (by
        simpa only [mem_closedBall,dist_zero_right] using (triangleKleinCorner_norm j).le)]
    change _ = kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ B)
      (kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ ((1:SL(2,ℝ))*A)) (triangleKleinCorner j))
    rw [one_mul]
  have h := kleinAction_origin_fixed_iff_top_height_double C
  change kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ C) Complex.I = Complex.I ↔
    (C • (⟨⟨0,2⟩,by norm_num⟩:ℍ)).im = 2*(C • UpperHalfPlane.I).im at h
  unfold finiteOriginRootCornerWordHit
  rw [hC,hAct,hAct] at h
  exact h.symm

/-- Each genuine cubic corner has its unique measurable red frame in the
actual original half-open root period. Its action on any measurable
family of upper-half-plane points is measurable in the same original
root development. -/
theorem exists_measurable_finiteOrigin_cubic_corner_red_frame {X : Type*}
    [MeasurableSpace X] (F : ClassicalFiniteGeometrySource)
    (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (hN : ∀ x, 2 ≤ (t x).val.1.numLeaves)
    (v : ∀ x, Vertex (.inl (t x).val)) (hv : Measurable (fun x => (v x).val))
    (hCubic : ∀ x, (vertexAngles (.inl (t x).val) (v x)).isSome) (j : Fin 3) :
    ∃ (f : X → ℍ) (δ : ∀ x, (F.realize (t x)).cusps.lift.group),
      Measurable f ∧
      (∀ u : X → ℍ, Measurable u → Measurable (fun x =>
        ((finiteOriginUnitFrame (t x) (F.realize (t x)))⁻¹*(δ x:SL(2,ℝ))) • u x)) ∧ ∀ x,
      let R := F.realize (t x)
      let P := finiteOriginUnitFrame (t x) R
      let G := finiteOriginKleinTileCorner (t x) R (v x,1)
      let A := P⁻¹*(δ x:SL(2,ℝ))
      (f x).re ∈ Ico (0:ℝ) 1 ∧
        f x ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (G j) = Complex.I ∧
        klein (A⁻¹ • f x) = finiteOriginKleinDualCenter (t x) R (v x,1) := by
  let : MeasurableSpace SL(2,ℝ) := borel SL(2,ℝ)
  let : BorelSpace SL(2,ℝ) := ⟨rfl⟩
  let R (x : X) := F.realize (t x)
  let P (x : X) := finiteOriginUnitFrame (t x) (R x)
  let S (x : X) := finiteOriginKleinChart (t x) (R x) (v x)
  let G (x : X) := finiteOriginKleinTileCorner (t x) (R x) (v x,1)
  let A (x : X) (d : (R x).cusps.lift.group) := (P x)⁻¹*(d:SL(2,ℝ))
  let angles (x : X) := vertexAngles (.inl (t x).val) (v x)
  let ab (x : X) : ℝ × ℝ := (angles x).getD (0,0)
  have hV (x : X) : angles x = some (ab x) := by
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (hCubic x)
    change angles x = some a at ha
    simp [ab,ha]
  have hActual (x : X) : vertexAngles (.inl (t x).val) (v x) = some (ab x) := hV x
  have hab : Measurable ab := by
    let read (p : Option (List Bool)) (x : X) :=
      p.bind (fun a => (trace (.inl (t x).val) a).bind (fun q => nodeAngles (.inl (t x).val) q.1))
    have hPair : Measurable (fun q : X × Option (List Bool) => read q.2 q.1) := by
      apply measurable_prod_option
      · exact measurable_const
      · exact measurable_from_prod_countable_left (fun p =>
          (measurable_trace_angles p).comp ((measurable_inl.comp measurable_subtype_coe).comp ht))
    have ha : Measurable angles := hPair.comp (measurable_id.prodMk hv)
    exact (measurable_getD (0,0)).comp ha
  let ρ (x : X) := Real.sin (ab x).1 / Real.sin ((ab x).1+(ab x).2)
  let re (x : X) := ρ x * Real.cos (ab x).2
  let im (x : X) := ρ x * Real.sin (ab x).2
  have hIm (x : X) : 0 < im x := by
    obtain ⟨y,h,hyR,hyI,hy,_⟩ :=
      actual_finite_cubic_exactly_three_site_poles (t x) (R x) (hN x) (v x) (ab x) (hActual x) 1
    change 0 < ρ x * Real.sin (ab x).2
    rw [←hyI]
    exact y.im_pos
  let localY (x : X) : ℍ := ⟨⟨re x,im x⟩,hIm x⟩
  let Y (x : X) : ℍ := (R x).geometry.atlas.chart (v x) • localY x
  have hGeom (x : X) : finiteOriginKleinDualCenter (t x) (R x) (v x,1) = klein (Y x) := by
    have h := (actual_finite_atlas_plane_eq_dual_support (t x) (R x) (v x,1)).2.2
    simp only [hActual x] at h
    obtain ⟨u,huR,huI,hu⟩ := h
    have hU : u = localY x := UpperHalfPlane.ext (Complex.ext huR huI)
    rw [hu,hU]
    change klein (((1:SL(2,ℝ))*S x) • localY x) = klein _
    rw [one_mul,←mk_smul (S x),finiteOriginKleinChart_mk]
  have hy : Measurable localY := by
    have hρ : Measurable ρ := (Real.continuous_sin.measurable.comp hab.fst).div
      (Real.continuous_sin.measurable.comp (hab.fst.add hab.snd))
    have hre : Measurable re := hρ.mul (Real.continuous_cos.measurable.comp hab.snd)
    have him : Measurable im := hρ.mul (Real.continuous_sin.measurable.comp hab.snd)
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    have hM : Measurable (fun x : X => ((re x:ℝ):ℂ)+((im x:ℝ):ℂ)*Complex.I) :=
      (Complex.continuous_ofReal.measurable.comp hre).add
        ((Complex.continuous_ofReal.measurable.comp him).mul_const Complex.I)
    have he : (UpperHalfPlane.coe ∘ localY) =
        (fun x : X => ((re x:ℝ):ℂ)+((im x:ℝ):ℂ)*Complex.I) := by
      funext x
      apply Complex.ext <;> simp [localY,Complex.mul_re,Complex.mul_im]
    rwa [he]
  have hY : Measurable Y := measurable_actual_developed_point_family _
    ((measurable_inl.comp measurable_subtype_coe).comp ht)
    (fun x => (R x).geometry.atlas) v hv localY hy
  let Fp (x : X) (z : ℍ) : Prop :=
    z.re ∈ Ico (0:ℝ) 1 ∧ z ∈ frontier (originHeightCell (R x).cusps.lift.group (P x)) ∧
      ∃ d : (R x).cusps.lift.group, z = A x d • Y x ∧
        kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ (A x d)) (G x j) = Complex.I
  have hPole (x : X) : ‖G x j‖ = 1 := finiteOriginKleinTileCorner_norm (t x) (R x) (v x,1) j
  have hSeed (x : X) : ∃ p : ℍ, Fp x p := by
    obtain ⟨y,_,d,hy,_,hI,hF,_⟩ :=
      actual_finite_cubic_corner_two_red_sides_in_order (t x) (R x) (hN x) (v x) (ab x) (hActual x) 1 j
    have hE : y = Y x := klein_injective (hy.symm.trans (hGeom x))
    rw [hE] at hF
    obtain ⟨d',hI',hRe,hF'⟩ :=
      actual_finite_corner_red_lift_in_unit_period (t x) (R x) d (G x j) (hPole x) (Y x) hI hF
    exact ⟨A x d' • Y x,hRe,hF',d',rfl,hI'⟩
  choose f hf using hSeed
  let Fword (w : FreeGroup ℕ) (x : X) := (P x)⁻¹ • (finiteOriginDeckWord w (t x) • Y x)
  let E (w : FreeGroup ℕ) : Set X := {x | finiteOriginRootCornerWordHit F (t x) (v x) j w ∧
    (Fword w x).re ∈ Ico (0:ℝ) 1}
  have hFm (w : FreeGroup ℕ) : Measurable (Fword w) :=
    ((measurable_finiteOriginUnitFrame F).inv.comp ht).smul (((measurable_finiteOriginDeckWord w).comp ht).smul hY)
  have hE (w : FreeGroup ℕ) : MeasurableSet (E w) :=
    (measurableSet_finiteOriginRootCornerWordHit F t ht v hv j w).inter
      ((UpperHalfPlane.continuous_re.measurable.comp (hFm w)) measurableSet_Ico)
  have hWord (x : X) (d : (R x).cusps.lift.group) :
      ∃ w : FreeGroup ℕ, finiteOriginDeckWord w (t x) = (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) := by
    apply Set.mem_range.mp
    rw [finiteOriginDeckWord_range (t x) (R x)]
    rw [(R x).cusps.lift.projects]
    exact ((R x).cusps.lift.equivalence d).property
  have hDeck (x : X) (w : FreeGroup ℕ) :
      ∃ d : (R x).cusps.lift.group, (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) = finiteOriginDeckWord w (t x) := by
    let H := actualGroup (R x).geometry.atlas (R x).geometry.holonomy
    have he : finiteOriginDeckWord w (t x) ∈ Deck H := by
      change finiteOriginDeckWord w (t x) ∈ (Deck (actualGroup (R x).geometry.atlas
        (R x).geometry.holonomy) : Set PSL2)
      rw [←finiteOriginDeckWord_range (t x) (R x)]
      exact mem_range_self w
    let a : Deck H := ⟨_,he⟩
    let d := (R x).cusps.lift.equivalence.symm a
    refine ⟨d,?_⟩
    rw [(R x).cusps.lift.projects,(R x).cusps.lift.equivalence.apply_symm_apply]
  have hAction (x : X) (w : FreeGroup ℕ) (d : (R x).cusps.lift.group)
      (hD : (QuotientGroup.mk (d:SL(2,ℝ)):PSL2) = finiteOriginDeckWord w (t x)) :
      Fword w x = A x d • Y x := by
    change (P x)⁻¹ • (finiteOriginDeckWord w (t x) • Y x) = ((P x)⁻¹*(d:SL(2,ℝ))) • Y x
    rw [mul_smul,←mk_smul (d:SL(2,ℝ)),hD]
  have hExists (x : X) : ∃ w : FreeGroup ℕ, x ∈ E w ∧ f x = Fword w x := by
    obtain ⟨hRe,_,d,hd,hI⟩ := hf x
    obtain ⟨w,hw⟩ := hWord x d
    have h := (finiteOriginRootCornerWordHit_iff_ideal F (t x) (v x) j w d hw.symm).mpr hI
    refine ⟨w,⟨h,?_⟩,hd.trans (hAction x w d hw.symm).symm⟩
    rwa [hAction x w d hw.symm,←hd]
  have hUniq (x : X) (w : FreeGroup ℕ) (hW : x ∈ E w) : f x = Fword w x := by
    obtain ⟨hRe,_,d,hd,hI⟩ := hf x
    obtain ⟨e,he⟩ := hDeck x w
    have h' := (finiteOriginRootCornerWordHit_iff_ideal F (t x) (v x) j w e he).mp hW.1
    have hR := hW.2
    rw [hAction x w e he] at hR
    rw [hd,hAction x w e he]
    exact actual_finite_root_corner_lift_unique_in_unit_period (t x) (R x) d e (G x j)
      (hPole x) (Y x) hI h' (by simpa only [hd] using hRe) hR
  have hMeas : Measurable f := by
    intro U hU
    have hPre : f ⁻¹' U = ⋃ w : FreeGroup ℕ, E w ∩ ((Fword w) ⁻¹' U) := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨w,hw,h⟩ := hExists x
        exact ⟨w,hw,by rwa [mem_preimage,←h]⟩
      · rintro ⟨w,hw,hx⟩
        change f x ∈ U
        rwa [hUniq x w hw]
    rw [hPre]
    exact MeasurableSet.iUnion (fun w => (hE w).inter ((hFm w) hU))
  have hFrame (x : X) := (hf x).2.2
  choose δ hδ using hFrame
  have hWordActs (x : X) (w : FreeGroup ℕ) (hw : x ∈ E w) (z : ℍ) :
      A x (δ x) • z = (P x)⁻¹ • (finiteOriginDeckWord w (t x) • z) := by
    obtain ⟨e,he⟩ := hDeck x w
    have h' := (finiteOriginRootCornerWordHit_iff_ideal F (t x) (v x) j w e he).mp hw.1
    obtain ⟨n,hn⟩ := actual_finite_root_lifts_same_corner_differ_by_period (t x) (R x)
      (δ x) e (G x j) (hPole x) (hδ x).2 h'
    have hc : A x (δ x) • Y x = A x e • Y x :=
      (hδ x).1.symm.trans ((hUniq x w hw).trans (hAction x w e he))
    have hEqual := congrArg UpperHalfPlane.re ((hn (Y x)).symm.trans hc)
    rw [UpperHalfPlane.vadd_re] at hEqual
    have hn0 : (n:ℝ) = 0 := by linarith only [hEqual]
    have hnz : n = 0 := by exact_mod_cast hn0
    change ((P x)⁻¹*(δ x:SL(2,ℝ))) • z = _
    rw [hn z,hnz,Int.cast_zero,zero_vadd,mul_smul,←mk_smul (e:SL(2,ℝ)),he]
  have hMeasFrame (u : X → ℍ) (hu : Measurable u) :
      Measurable (fun x => A x (δ x) • u x) := by
    let g (w : FreeGroup ℕ) (x : X) := (P x)⁻¹ • (finiteOriginDeckWord w (t x) • u x)
    have hg (w : FreeGroup ℕ) : Measurable (g w) :=
      ((measurable_finiteOriginUnitFrame F).inv.comp ht).smul
        (((measurable_finiteOriginDeckWord w).comp ht).smul hu)
    intro U hU
    have hPre : (fun x => A x (δ x) • u x) ⁻¹' U = ⋃ w : FreeGroup ℕ, E w ∩ (g w ⁻¹' U) := by
      ext x
      rw [mem_iUnion]
      constructor
      · intro hx
        obtain ⟨w,hw,_⟩ := hExists x
        refine ⟨w,hw,?_⟩
        change (P x)⁻¹ • (finiteOriginDeckWord w (t x) • u x) ∈ U
        rwa [←hWordActs x w hw (u x)]
      · rintro ⟨w,hw,hx⟩
        change A x (δ x) • u x ∈ U
        rwa [hWordActs x w hw (u x)]
    rw [hPre]
    exact MeasurableSet.iUnion (fun w => (hE w).inter (hg w hU))
  refine ⟨f,δ,hMeas,hMeasFrame,fun x => ⟨(hf x).1,(hf x).2.1,(hδ x).2,?_⟩⟩
  change klein ((A x (δ x))⁻¹ • f x) = _
  rw [(hδ x).1,inv_smul_smul,hGeom]

/-- Each genuine cubic corner has its unique measurable red point in the
actual original half-open root period, with its specified original ideal
pole. The point carries the same cubic center as the atlas construction. -/
theorem exists_measurable_finiteOrigin_cubic_corner_red_point {X : Type*}
    [MeasurableSpace X] (F : ClassicalFiniteGeometrySource)
    (t : X → StrictFiniteTree 0) (ht : Measurable t)
    (hN : ∀ x, 2 ≤ (t x).val.1.numLeaves)
    (v : ∀ x, Vertex (.inl (t x).val)) (hv : Measurable (fun x => (v x).val))
    (hCubic : ∀ x, (vertexAngles (.inl (t x).val) (v x)).isSome) (j : Fin 3) :
    ∃ f : X → ℍ, Measurable f ∧ ∀ x,
      let R := F.realize (t x)
      let P := finiteOriginUnitFrame (t x) R
      let G := finiteOriginKleinTileCorner (t x) R (v x,1)
      (f x).re ∈ Ico (0:ℝ) 1 ∧
        f x ∈ frontier (originHeightCell R.cusps.lift.group P) ∧
        ∃ d : R.cusps.lift.group, let A := P⁻¹*(d:SL(2,ℝ))
          kleinAction (Matrix.SpecialLinearGroup.mapGL ℝ A) (G j) = Complex.I ∧
          klein (A⁻¹ • f x) = finiteOriginKleinDualCenter (t x) R (v x,1) := by
  obtain ⟨f,δ,hf,_,h⟩ := exists_measurable_finiteOrigin_cubic_corner_red_frame F t ht hN v hv hCubic j
  refine ⟨f,hf,fun x => ?_⟩
  obtain ⟨hRe,hRed,hInf,hEq⟩ := h x
  exact ⟨hRe,hRed,δ x,hInf,hEq⟩

end WP.V5.Brownian.BC
