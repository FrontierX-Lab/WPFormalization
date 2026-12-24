import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteLeafHorocycles
import Papers.WP.Proof.Spectral.CriticalMatching.ReferenceCutModel.LiftedConjugacy

/-! The actual unit horocycles are carried by the same complete quotient
map when the peripheral frames agree up to deck conjugacy and orientation. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Brownian.BC

open WP.V5.Brownian.BC.Geometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Task2.CriticalMoving.Joint WP.V5.Stage1.ReferenceCutModel
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.Geometry.HyperbolicModel.Axial.ParabolicDeformation WP.V5.Stage1.CuspFourier
open WP.V5.Spectral.ActualFilledNormal

/-- The same original labelled unit horocycle on the coherent lift. -/
def liftedLabelledUnitHorocycle {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) : Set (SLQuotient Γ C.lift) :=
  liftForward Γ C.lift ⁻¹' cuspUnitHorocycle C j

private theorem labelled_unit_displacement_at_height {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (z : ℍ) :
    let A := C.atlas.scaling (C.labels j)
    dist z ((C.peripheral.generator j : PSL2) • z) =
      2*Real.arsinh (1 / (2*(A⁻¹ • z).im)) := by
  intro A
  let U := C.atlas.generator (C.labels j)
  have hU : (QuotientGroup.mk (U : SL(2,ℝ)) : PSL2) = (C.peripheral.generator j : PSL2) :=
    (C.lift.projects U).trans (C.generator_eq j).symm
  have hFrame : inFrame A U = unipotent 1 ∨ inFrame A U = -unipotent 1 :=
    atlas_generator_signed_frame C.lift.group C.atlas (C.labels j)
  rw [←hU]
  change dist z ((U : SL(2,ℝ)) • z) = _
  rw [←(isometry_smul ℍ A⁻¹).dist_eq z ((U : SL(2,ℝ)) • z)]
  have hMove : A⁻¹ • ((U : SL(2,ℝ)) • z) = inFrame A U • (A⁻¹ • z) := by
    simp only [inFrame,mul_smul,smul_inv_smul]
  rw [hMove,signed_unipotent_action _ _ hFrame,horizontal_displacement,abs_one]

private theorem labelled_unit_height_iff_displacement {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) (z : ℍ) :
    let A := C.atlas.scaling (C.labels j)
    (A⁻¹ • z).im = 1 ↔ dist z ((C.peripheral.generator j : PSL2) • z) = 2*Real.arsinh (1/2) := by
  intro A
  rw [labelled_unit_displacement_at_height]
  constructor
  · intro h
    rw [show (C.atlas.scaling (C.labels j))⁻¹ • z = _ from rfl,h,mul_one]
  · intro h
    have hD := Real.arsinh_injective ((mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) h))
    change 1/(2*(A⁻¹ • z).im) = (1:ℝ)/2 at hD
    field_simp [(A⁻¹ • z).im_ne_zero] at hD
    linarith only [hD]

/-- Intrinsic unit height is the primitive displacement level upstairs,
then projected into the same coherent quotient. -/
theorem liftedLabelledUnitHorocycle_eq_projected_level {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (j : Fin n) :
    liftedLabelledUnitHorocycle C j = WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group ''
      {z | dist z ((C.peripheral.generator j : PSL2) • z) = 2*Real.arsinh (1/2)} := by
  let A := C.atlas.scaling (C.labels j)
  let H (x : ℝ) : ℍ := ⟨⟨x,1⟩,one_pos⟩
  ext p
  change liftForward Γ C.lift p ∈ cuspUnitHorocycle C j ↔ _
  constructor
  · rintro ⟨x,hx⟩
    let z := A • H x
    have hz : (A⁻¹ • z).im = 1 := by rw [show z = _ from rfl,inv_smul_smul]; rfl
    refine ⟨z,(labelled_unit_height_iff_displacement C j z).mp hz,?_⟩
    exact (liftForward_bijective Γ C.lift).injective hx
  · rintro ⟨z,hz,rfl⟩
    have hz' : (A⁻¹ • z).im = 1 := (labelled_unit_height_iff_displacement C j z).mpr hz
    let x := (A⁻¹ • z).re
    have hH : H x = A⁻¹ • z := UpperHalfPlane.ext_re_im rfl hz'.symm
    refine ⟨x,?_⟩
    change projection Γ (A • H x) = projection Γ z
    rw [hH,smul_inv_smul]

private theorem inverse_psl_action_distance (a : PSL2) (z : ℍ) :
    dist z (a⁻¹ • z) = dist z (a • z) := by
  rw [←(isometry_smul ℍ a).dist_eq z (a⁻¹ • z),smul_inv_smul,dist_comm]

/-- A single conjugacy of complete surfaces carries the actual chosen
unit horocycle. Deck adjustment of its primitive generator leaves the
quotient map unchanged. Reversing the generator leaves its level set. -/
theorem completeLiftedConjugacy_image_liftedLabelledUnitHorocycle
    {Γ Λ : SurfaceGroup} {n m : ℕ} (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Λ m)
    (a : PSL2) (hGroup : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group)
    (i : Fin n) (j : Fin m) (b : Deck Λ)
    (hMatch : a*(C.peripheral.generator i : PSL2)*a⁻¹ =
        (b:PSL2)*(D.peripheral.generator j : PSL2)*(b:PSL2)⁻¹ ∨
      a*(C.peripheral.generator i : PSL2)*a⁻¹ =
        (b:PSL2)*(D.peripheral.generator j : PSL2)⁻¹*(b:PSL2)⁻¹) :
    completeLiftedConjugacy Γ Λ C.lift D.lift a hGroup '' liftedLabelledUnitHorocycle C i =
      liftedLabelledUnitHorocycle D j := by
  let e := completeLiftedConjugacy Γ Λ C.lift D.lift a hGroup
  let c := (b:PSL2)⁻¹*a
  let g := (C.peripheral.generator i : PSL2)
  let h := (D.peripheral.generator j : PSL2)
  have hAct : c*g*c⁻¹ = h ∨ c*g*c⁻¹ = h⁻¹ := by
    have hRe : c*g*c⁻¹ = (b:PSL2)⁻¹*(a*g*a⁻¹)*(b:PSL2) := by dsimp only [c]; group
    rcases hMatch with hm | hm
    · left
      rw [hRe,show a*g*a⁻¹ = (b:PSL2)*h*(b:PSL2)⁻¹ from hm]
      group
    · right
      rw [hRe,show a*g*a⁻¹ = (b:PSL2)*h⁻¹*(b:PSL2)⁻¹ from hm]
      group
  have hDis (z : ℍ) : dist (c • z) (h • (c • z)) = dist z (g • z) := by
    rcases hAct with hh | hh
    · have he : h • (c • z) = c • (g • z) := by
        have hm : h*c = c*g := by rw [←hh]; group
        exact (mul_smul h c z).symm.trans (by rw [hm,mul_smul])
      rw [he,(isometry_smul ℍ c).dist_eq]
    · have he : h⁻¹ • (c • z) = c • (g • z) := by
        have hm : h⁻¹*c = c*g := by rw [←hh]; group
        exact (mul_smul h⁻¹ c z).symm.trans (by rw [hm,mul_smul])
      rw [←inverse_psl_action_distance h (c • z),he,(isometry_smul ℍ c).dist_eq]
  have hProj (z : ℍ) : e (WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group z) =
      WP.Geometry.HyperbolicModel.OrbitSurface.projection D.lift.group (c • z) := by
    rw [completeLiftedConjugacy_projection]
    let b₀ := D.lift.equivalence.symm b⁻¹
    have hB : (QuotientGroup.mk (b₀:SL(2,ℝ)) : PSL2) = (b:PSL2)⁻¹ :=
      (D.lift.projects b₀).trans (congrArg (fun x : Deck Λ => (x:PSL2)) (D.lift.equivalence.apply_symm_apply b⁻¹))
    have hh : (b₀:SL(2,ℝ)) • (a • z) = c • z := by
      change (QuotientGroup.mk (b₀:SL(2,ℝ)) : PSL2) • (a • z) = _
      rw [hB,←mul_smul]
    rw [←hh]
    exact (WP.Geometry.HyperbolicModel.OrbitSurface.projection_smul D.lift.group b₀ (a • z)).symm
  rw [liftedLabelledUnitHorocycle_eq_projected_level C i,liftedLabelledUnitHorocycle_eq_projected_level D j]
  ext q
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    refine ⟨c • z,?_,(hProj z).symm⟩
    change dist (c • z) (h • (c • z)) = _
    rwa [hDis]
  · rintro ⟨z,hz,rfl⟩
    let w := c⁻¹ • z
    have hW : c • w = z := smul_inv_smul c z
    refine ⟨WP.Geometry.HyperbolicModel.OrbitSurface.projection C.lift.group w,⟨w,?_,rfl⟩,?_⟩
    · change dist w (g • w) = _
      rw [←hDis,hW]
      exact hz
    · rw [hProj,hW]

/-- The original distance infimum between two actual labelled unit
horocycles, evaluated in the true complete coherent lift. -/
def liftedLabelledUnitProxyDistance {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i j : Fin n) : ℝ :=
  letI := C.discrete
  sInf {r | ∃ x ∈ liftedLabelledUnitHorocycle C i,
    ∃ y ∈ liftedLabelledUnitHorocycle C j, r = dist x y}

/-- With one complete conjugacy matching both physical cusps, the
unscaled original unit-horocycle proxy distance is exactly preserved. -/
theorem liftedLabelledUnitProxyDistance_conj
    {Γ Λ : SurfaceGroup} {n m : ℕ} (C : LabelledCuspGeometry Γ n) (D : LabelledCuspGeometry Λ m)
    (a : PSL2) (hGroup : Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group)
    (i₀ i₁ : Fin n) (j₀ j₁ : Fin m) (b₀ b₁ : Deck Λ)
    (h₀ : a*(C.peripheral.generator i₀ : PSL2)*a⁻¹ =
        (b₀:PSL2)*(D.peripheral.generator j₀ : PSL2)*(b₀:PSL2)⁻¹ ∨
      a*(C.peripheral.generator i₀ : PSL2)*a⁻¹ =
        (b₀:PSL2)*(D.peripheral.generator j₀ : PSL2)⁻¹*(b₀:PSL2)⁻¹)
    (h₁ : a*(C.peripheral.generator i₁ : PSL2)*a⁻¹ =
        (b₁:PSL2)*(D.peripheral.generator j₁ : PSL2)*(b₁:PSL2)⁻¹ ∨
      a*(C.peripheral.generator i₁ : PSL2)*a⁻¹ =
        (b₁:PSL2)*(D.peripheral.generator j₁ : PSL2)⁻¹*(b₁:PSL2)⁻¹) :
    liftedLabelledUnitProxyDistance C i₀ i₁ = liftedLabelledUnitProxyDistance D j₀ j₁ := by
  let _ := C.discrete
  let _ := D.discrete
  let e := completeLiftedConjugacy Γ Λ C.lift D.lift a hGroup
  have hIso : Isometry e := completeLiftedConjugacy_isometry Γ Λ C.lift D.lift a hGroup
  have hA : e '' liftedLabelledUnitHorocycle C i₀ = liftedLabelledUnitHorocycle D j₀ :=
    completeLiftedConjugacy_image_liftedLabelledUnitHorocycle C D a hGroup i₀ j₀ b₀ h₀
  have hB : e '' liftedLabelledUnitHorocycle C i₁ = liftedLabelledUnitHorocycle D j₁ :=
    completeLiftedConjugacy_image_liftedLabelledUnitHorocycle C D a hGroup i₁ j₁ b₁ h₁
  unfold liftedLabelledUnitProxyDistance
  apply congrArg sInf
  ext r
  change
    (∃ x ∈ liftedLabelledUnitHorocycle C i₀, ∃ y ∈ liftedLabelledUnitHorocycle C i₁, r = dist x y) ↔
    (∃ x ∈ liftedLabelledUnitHorocycle D j₀, ∃ y ∈ liftedLabelledUnitHorocycle D j₁, r = dist x y)
  rw [←hA,←hB]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨e x,mem_image_of_mem _ hx,e y,mem_image_of_mem _ hy,(hIso.dist_eq x y).symm⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨x,hx,y,hy,hIso.dist_eq x y⟩

/-- The same unit proxy on the physical PSL quotient, independently of
the coherent SL lift chosen to compute its metric. -/
theorem liftedLabelledUnitProxyDistance_eq_psl {Γ : SurfaceGroup} {n : ℕ}
    (C : LabelledCuspGeometry Γ n) (i j : Fin n) :
    liftedLabelledUnitProxyDistance C i j =
      sInf {r | ∃ x ∈ cuspUnitHorocycle C i, ∃ y ∈ cuspUnitHorocycle C j,
        r = quotientDistance Γ x y} := by
  let _ := C.discrete
  let e := liftEquiv Γ C.lift
  unfold liftedLabelledUnitProxyDistance
  apply congrArg sInf
  ext r
  change (∃ x, e x ∈ cuspUnitHorocycle C i ∧ ∃ y, e y ∈ cuspUnitHorocycle C j ∧ r = dist x y) ↔ _
  constructor
  · rintro ⟨x,hx,y,hy,h⟩
    exact ⟨e x,hx,e y,hy,h.trans (lift_distance Γ C.lift x y)⟩
  · rintro ⟨x,hx,y,hy,h⟩
    obtain ⟨u,rfl⟩ := e.surjective x
    obtain ⟨v,rfl⟩ := e.surjective y
    exact ⟨u,hx,v,hy,h.trans (lift_distance Γ C.lift u v).symm⟩

end WP.V5.Brownian.BC
