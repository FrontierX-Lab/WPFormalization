import Papers.WP.Proof.Geometry.ActualUniformCusps.Generators

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.UniformCusps
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.FN
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicMargulis
open WP.Geometry.HyperbolicModel.Axial.AxisClassification
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)

def uniformHeight (e:ℝ):ℝ:=1/(2*Real.sinh e)
lemma uniform_height_pos (e:ℝ) (he:0 < e):0 < uniformHeight e:=
  one_div_pos.mpr (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr he))

def tailLift (j:Fin C.atlas.count) (e:ℝ) (he:0 < e) (p:Cusps.Cylinder (uniformHeight e)):ℍ:=
  C.atlas.scaling j • Cusps.upperPoint p.val.1
    ⟨p.val.2,lt_trans (uniform_height_pos e he) p.property.2⟩

def uniformTail (j:Fin C.atlas.count) (e:ℝ) (he:0 < e):
    Cusps.Cylinder (uniformHeight e)→OrbitSurface C.lift.group:=
  fun p=>OrbitSurface.projection C.lift.group (tailLift C j e he p)

lemma tail_lift_coordinates (j:Fin C.atlas.count) (e:ℝ) (he:0 < e)
    (p:Cusps.Cylinder (uniformHeight e)):
    cuspCoordinates (C.atlas.scaling j) (tailLift C j e he p)=(p.val.1,Real.log p.val.2) := by
  simp [tailLift,cuspCoordinates,horizontalCoordinates,Cusps.upperPoint]

lemma tail_lift_mem_region (j:Fin C.atlas.count) (e:ℝ) (he:0 < e)
    (p:Cusps.Cylinder (uniformHeight e)):
    tailLift C j e he p∈displacementRegion (C.atlas.generator j) e := by
  apply (displacementRegion_inFrame (C.atlas.scaling j) (C.atlas.generator j) e _).mpr
  apply (signed_mem_horoball_iff _ 1 e (generator_signed_frame C j) he _).mp
  change |(1:ℝ)|/(2*Real.sinh e) < _
  simpa [uniformHeight,Cusps.upperPoint,UpperHalfPlane.im] using p.property.2


/-- Uniform physical cusp-tail injection on the SAME actual quotient,
proved from the primitive source generator and actual Margulis geometry. -/
theorem uniform_tail_injective (j:Fin C.atlas.count) (e:ℝ) (he:0 < e) (hes:e≤1/4):
    Function.Injective (uniformTail C j e he) := by
  have :=C.discrete
  have :=C.free
  intro p q hpq
  have hz:=tail_lift_mem_region C j e he p
  have hw:=tail_lift_mem_region C j e he q
  obtain ⟨a,ha⟩:=(OrbitSurface.projection_eq_iff C.lift.group _ _).mp hpq
  change (a:SL(2,ℝ)) • tailLift C j e he p=tailLift C j e he q at ha
  obtain ⟨m,hm⟩:=parabolic_identification_is_power C.lift.group (C.atlas.generator j)
    (generator_primitive C j).1 (generator_abs_trace C j) (generator_primitive C j).2 e hes a
    (tailLift C j e he p) hz (by rwa [ha])
  have ha':(C.atlas.generator j:SL(2,ℝ))^m • tailLift C j e he p=tailLift C j e he q:=by
    simpa only [hm,Subgroup.coe_zpow] using ha
  have hc:=congrArg (cuspCoordinates (C.atlas.scaling j)) ha'
  rw [cuspCoordinates_zpow (C.atlas.scaling j) (C.atlas.generator j) 1
    (generator_signed_frame C j),tail_lift_coordinates,tail_lift_coordinates] at hc
  have hx:=congrArg Prod.fst hc
  have hy:=congrArg Prod.snd hc
  dsimp only at hx hy
  rw [mul_one] at hx
  have hmlo:(-1:ℝ) < m:=by linarith [p.property.1.2,q.property.1.1]
  have hmhi:(m:ℝ) < 1:=by linarith [p.property.1.1,q.property.1.2]
  have hmzero:m=0:=by
    have hl:(-1:ℤ) < m:=by exact_mod_cast hmlo
    have hh:m < (1:ℤ):=by exact_mod_cast hmhi
    omega
  apply Subtype.ext
  apply Prod.ext
  · simpa only [hmzero,Int.cast_zero,add_zero] using hx
  · have hh:=congrArg Real.exp hy
    simpa only [Real.exp_log (lt_trans (uniform_height_pos e he) p.property.2),
      Real.exp_log (lt_trans (uniform_height_pos e he) q.property.2)] using hh

lemma uniform_tail_range (j:Fin C.atlas.count) (e:ℝ) (he:0<e):
    Set.range (uniformTail C j e he)=cuspRegion C.lift.group e (C.atlas.generator j) := by
  ext p
  constructor
  · rintro ⟨q,rfl⟩
    exact ⟨tailLift C j e he q,tail_lift_mem_region C j e he q,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let w:ℍ:=(C.atlas.scaling j)⁻¹ • z
    have hw:w∈displacementRegion (inFrame (C.atlas.scaling j) (C.atlas.generator j)) e:=
      (displacementRegion_inFrame _ _ e w).mp (by simpa only [w,smul_inv_smul] using hz)
    have hy:uniformHeight e<w.im:=by
      have hh: w∈horoball 1 e:=
        (signed_mem_horoball_iff _ 1 e (generator_signed_frame C j) he w).mpr hw
      simpa only [horoball,abs_one,uniformHeight,Set.mem_ofPred_eq] using hh
    let q:Cusps.Cylinder (uniformHeight e):=
      ⟨(Int.fract w.re,w.im),⟨Int.fract_nonneg _,Int.fract_lt_one _⟩,hy⟩
    refine ⟨q,?_⟩
    have hp:Function.Periodic (fun x:ℝ=>Cusps.horocyclePoint C.lift.group (C.atlas.scaling j)
        x ⟨w.im,w.im_pos⟩) 1:=fun x=>C.atlas.periodOne j x _
    have hperiod:=hp.sub_int_mul_eq (x:=w.re) (Int.floor w.re)
    have hp':uniformTail C j e he q=Cusps.horocyclePoint C.lift.group (C.atlas.scaling j)
        w.re ⟨w.im,w.im_pos⟩:=by
      simpa only [q,uniformTail,tailLift,Cusps.horocyclePoint,Int.fract,mul_one] using hperiod
    rw [hp']
    change OrbitSurface.projection C.lift.group ((C.atlas.scaling j) • Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩)=_
    have hwpoint:Cusps.upperPoint w.re ⟨w.im,w.im_pos⟩=w:=by
      apply UpperHalfPlane.ext
      change (w.re:ℂ)+(w.im:ℂ)*Complex.I=(w:ℂ)
      exact Complex.re_add_im (w:ℂ)
    rw [hwpoint]
    simp only [w,smul_inv_smul]

lemma uniform_tail_range_open (j:Fin C.atlas.count) (e:ℝ) (he:0<e):
    IsOpen (Set.range (uniformTail C j e he)) := by
  rw [uniform_tail_range]
  exact (OrbitSurface.isOpenQuotientMap_projection C.lift.group).isOpenMap _
    (isOpen_displacementRegion _ _)

/-- Distinct ORIGINAL peripheral labels give disjoint uniform actual tails.
No extra disjointness certificate or finite-list completeness is supplied. -/
theorem uniform_tails_disjoint (e:ℝ) (he:0<e) (hes:e≤1/4)
    (i j:Fin C.atlas.count) (hij:i≠j):
    Disjoint (Set.range (uniformTail C i e he)) (Set.range (uniformTail C j e he)) := by
  have :=C.discrete
  have :=C.free
  rw [uniform_tail_range,uniform_tail_range]
  apply Set.disjoint_left.mpr
  intro p hpi hpj
  have hgi:C.atlas.generator i∈primitiveParabolics C.lift.group:=
    ⟨(generator_primitive C i).1,generator_abs_trace C i,(generator_primitive C i).2⟩
  have hgj:C.atlas.generator j∈primitiveParabolics C.lift.group:=
    ⟨(generator_primitive C j).1,generator_abs_trace C j,(generator_primitive C j).2⟩
  obtain ⟨a,ha⟩:=primitive_conjugate_of_cuspRegion_inter C.lift.group e hes _ _ hgi hgj p hpi hpj
  have hlabels:C.labels.symm i≠C.labels.symm j:=fun h=>hij (C.labels.symm.injective h)
  apply C.peripheral.distinct _ _ hlabels
  refine ⟨C.lift.equivalence a,?_⟩
  rcases ha with ha|ha
  · left
    simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence ha
  · right
    simpa only [map_mul,map_inv,generator_peripheral] using congrArg C.lift.equivalence ha

end WP.V5.Spectral.UniformCusps
