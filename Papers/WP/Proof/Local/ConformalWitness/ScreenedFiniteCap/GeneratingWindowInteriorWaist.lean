import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.FrickeGeneratingWindow
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.IntrinsicCore
import Papers.WP.Proof.Local.CutTree.WallGerms
import Papers.WP.Proof.Local.T0.ClassicalFuchsian

/-! A generating root window comes within its own radius of every simple
waist crossing the true convex-core interior. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open Set Metric
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Local.WindowGroup WP.V5.Local.WordGraphBorel WP.V5.Local.BallBorel
open WP.V5.Local.CutTree WP.V5.Local.CoreCover
open WP.Geometry.HyperbolicDirichlet WP.Geometry.PlanarFaces
open WP.V5.ClassicalFuchsian WP.V5.RootedHolonomy WP.V5.Stage1
open WP.Geometry.HyperbolicModel.FiniteCut (same_strict_sign)

/-- Every simple axial trace meeting the interior of the actual convex
core has a lift point in the generating radius. If it missed that ball,
all its short generators would preserve one side and force the whole core
into the closed half-plane of that side. -/
theorem interior_waist_meets_generating_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (N : ℕ)
    (hGen : generatedGroup (actualFullWindow Γ N) = Γ.val.group)
    (a : PSL2) (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a)
    (hs : hasSimpleWaistTrace Γ a)
    (hInt : (axisSet a ∩ interior (coreDomain Γ.val.group)).Nonempty) :
    ∃ z ∈ translatedAxis Γ a, dist UpperHalfPlane.I z ≤ (N : ℝ) := by
  by_contra hNo
  have hOff : UpperHalfPlane.I ∉ translatedAxis Γ a := fun h =>
    hNo ⟨_,h,by simp⟩
  let p : WaistSideRoot := ⟨((Γ,a),UpperHalfPlane.I),hp.1,ha,hOff⟩
  have hAll : Γ.val.group ≤ waistSideStabilizer p := by
    rw [← hGen]
    apply (Subgroup.closure_le (waistSideStabilizer p)).mpr
    intro g hg
    obtain ⟨hΓ,hd⟩ := (mem_actualFullWindow Γ N g).mp hg
    apply (mem_waistSideStabilizer_iff p g).mpr
    refine ⟨hΓ,fun t ht => ?_⟩
    have hBound := kleinSegment_in_rootBall (N : ℝ) UpperHalfPlane.I (g • UpperHalfPlane.I)
      (by simp) hd t
    exact hNo ⟨_,ht,hBound⟩
  let U := waistLiftSide p
  have hx : UpperHalfPlane.I ∈ U := mem_connectedComponentIn hOff
  have hU : IsPreconnected U := isPreconnected_connectedComponentIn
  have hInv : ∀ g ∈ Γ.val.group, ∀ z ∈ closure U, g • z ∈ closure U := by
    intro g hg z hz
    obtain ⟨b,hb,he⟩ := hAll hg
    let e : ℍ ≃ₜ ℍ := Homeomorph.smul (b : PSL2)
    have hB : e '' U = U := hb
    have hCl : e '' closure U = closure U := by rw [e.image_closure,hB]
    rw [← he, ← hCl]
    exact mem_image_of_mem e hz
  have hConv := (native_waistLift_closed_geometry p l hp hs).1
  have hC : coreDomain Γ.val.group ⊆ closure U :=
    coreDomain_subset_invariant_convex Γ.val.group (closure U)
      isClosed_closure hConv ⟨_,subset_closure hx⟩ (fun g => hInv g.val g.property)
  obtain ⟨f,hf,P,hP,hF⟩ := ha
  let b : PSLAxis Γ :=
    ⟨⟨a,hp.1⟩,f,hf,P,hP,hF,fun c m hm he => hp.2.2 c.val c.property m hm (congrArg Subtype.val he)⟩
  let cut : Fin 1 → PSLAxis Γ := fun _ => b
  let L : LiftedWall Γ cut := ⟨range f,0,1,by simp only [cut,b,Subgroup.coe_one,one_smul,Set.image_id']⟩
  have hL : axisSet a = L.val := axisSet_eq_range a f hf P hP hF
  let value := wallValue Γ cut L
  have hV : Continuous value := wallValue_continuous Γ cut L
  have hNZ (z : ℍ) (hz : z ∈ U) : value z ≠ 0 := by
    intro he
    have hWall : z ∈ axisSet a := hL.symm ▸ (wallValue_eq_zero_iff Γ cut L z).mp he
    have hLift : z ∈ translatedAxis Γ a :=
      mem_iUnion.mpr ⟨1,z,hWall,by simp only [Subgroup.coe_one,one_smul]⟩
    exact (connectedComponentIn_subset _ _ hz) hLift
  obtain ⟨s,hsL,hsK⟩ := hInt
  obtain ⟨⟨u,huK,hu⟩,⟨v,hvK,hv⟩⟩ :=
    wall_both_signs_in_neighborhood Γ cut L (hL ▸ hsL) (interior (coreDomain Γ.val.group))
      isOpen_interior hsK
  rcases lt_or_gt_of_ne (hNZ UpperHalfPlane.I hx) with hNeg | hPos
  · have hSide : U ⊆ {z | value z ≤ 0} := by
      intro z hz
      rcases same_strict_sign hU value hV.continuousOn hNZ UpperHalfPlane.I z hx hz with h | h
      · exact (hNeg.not_gt h.1).elim
      · exact h.2.le
    exact hu.not_ge (closure_minimal hSide (isClosed_le hV continuous_const)
      (hC (interior_subset huK)))
  · have hSide : U ⊆ {z | 0 ≤ value z} := by
      intro z hz
      rcases same_strict_sign hU value hV.continuousOn hNZ UpperHalfPlane.I z hx hz with h | h
      · exact h.2.le
      · exact (h.1.not_gt hPos).elim
    exact hv.not_ge (closure_minimal hSide (isClosed_le continuous_const hV)
      (hC (interior_subset hvK)))

/-- At a root whose window generates a noncyclic group, the physical
displacement gap is uniform in the generation radius. All the generators
would commute with a deck element below this gap. -/
theorem generating_window_half_displacement_gap
    (Γ : SurfaceGroup) (N : ℕ)
    (hGen : generatedGroup (actualFullWindow Γ N) = Γ.val.group)
    (hNC : ¬ IsCyclic (Deck Γ))
    (a : PSL2) (ha : a ∈ Γ.val.group) (hane : a ≠ 1) :
    Real.sinh (1/4) ≤ Real.exp (N : ℝ) * Real.sinh (displacement a / 2) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  by_contra! hLT
  let x := UpperHalfPlane.I
  let A := Real.sinh (displacement a / 2)
  have hA : 0 ≤ A := Real.sinh_nonneg_iff.mpr (div_nonneg dist_nonneg (by norm_num))
  have hExp : 1 ≤ Real.exp (N : ℝ) :=
    Real.one_le_exp_iff.mpr (Nat.cast_nonneg N)
  have haSmall : dist x (a • x) < 1/2 := by
    have hd : A < Real.sinh (1/4) :=
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hExp hA :
        A ≤ Real.exp (N : ℝ)*A).trans_lt hLT
    have hh := Real.sinh_strictMono.lt_iff_lt.mp hd
    change dist x (a • x) / 2 < 1/4 at hh
    linarith
  obtain ⟨c,_,_,hCent⟩ := exists_cyclic_centralizer Γ.val.group a ha hane
  have hC : Γ.val.group ≤ Subgroup.zpowers c := by
    rw [← hGen]
    apply (Subgroup.closure_le _).mpr
    intro b hb
    obtain ⟨hbΓ,hbN⟩ := (mem_actualFullWindow Γ N b).mp hb
    apply (hCent b hbΓ).mp
    apply commute_of_commute_conjugate Γ.val.group a b ha hane hbΓ
    apply commute_of_small_psl_displacement Γ.val.group a (b*a*b⁻¹) ha
      (Γ.val.group.mul_mem (Γ.val.group.mul_mem hbΓ ha) (Γ.val.group.inv_mem hbΓ)) x haSmall
    have hBias : dist x (b⁻¹ • x) ≤ (N : ℝ) := by
      have hd := (isometry_smul ℍ b).dist_eq x (b⁻¹ • x)
      rw [smul_inv_smul,dist_comm (b • x) x] at hd
      exact hd.symm ▸ hbN
    have hEq : dist x ((b*a*b⁻¹) • x) = dist (b⁻¹ • x) (a • (b⁻¹ • x)) := by
      rw [← (isometry_smul ℍ b⁻¹).dist_eq x ((b*a*b⁻¹) • x),mul_smul,mul_smul,inv_smul_smul]
    have hh := sinh_displacement_le Γ.val.group a ha hane x (b⁻¹ • x)
    change Real.sinh (dist (b⁻¹ • x) (a • (b⁻¹ • x)) / 2) ≤ Real.exp (dist x (b⁻¹ • x)) * A at hh
    rw [← hEq] at hh
    have hSmall := hh.trans_lt ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hBias) hA).trans_lt hLT)
    have hBound := Real.sinh_strictMono.lt_iff_lt.mp hSmall
    linarith
  exact hNC (Subgroup.isCyclic_of_le hC)

/-- Uniform generation controls the positive physical length of every
simple interior geodesic of the same convex core. -/
theorem interior_waist_length_gap_of_generating_window
    (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ)) (N : ℕ)
    (hGen : generatedGroup (actualFullWindow Γ N) = Γ.val.group)
    (hNC : ¬ IsCyclic (Deck Γ))
    (a : PSL2) (hp : IsPrimitiveIn Γ.val.group a) (ha : IsAxial a)
    (hs : hasSimpleWaistTrace Γ a)
    (hInt : (axisSet a ∩ interior (coreDomain Γ.val.group)).Nonempty) :
    Real.sinh (1/4) ≤ Real.exp (2 * (N : ℝ)) * Real.sinh (pslWaistLength a / 2) := by
  let : DiscreteTopology (Deck Γ) := Γ.property.1
  let := CoherentLift.native_free_of_torsionFree (Deck Γ) Γ.property.2
  let x := UpperHalfPlane.I
  obtain ⟨z,hz,hNear⟩ := interior_waist_meets_generating_window Γ l N hGen a hp ha hs hInt
  obtain ⟨b,w,hw,rfl⟩ := mem_iUnion.mp hz
  let g := (b : PSL2)
  let u := g*a*g⁻¹
  have hu : u ∈ Γ.val.group :=
    Γ.val.group.mul_mem (Γ.val.group.mul_mem b.property hp.1) (Γ.val.group.inv_mem b.property)
  have hu1 : u ≠ 1 := by
    intro h
    apply hp.2.1
    calc
      a = g⁻¹ * u * g := by unfold u; group
      _ = 1 := by rw [h,mul_one,inv_mul_cancel]
  obtain ⟨f,hf,P,hP,hTr⟩ := ha
  have hP' : pslWaistLength a = P := pslWaistLength_eq_period a f hf P hP hTr
  rw [axisSet_eq_range a f hf P hP hTr] at hw
  obtain ⟨s,rfl⟩ := hw
  let y := g • f s
  have hy : dist y (u • y) = pslWaistLength a := by
    change dist (g • f s) ((g*a*g⁻¹) • (g • f s)) = _
    rw [mul_smul,mul_smul,inv_smul_smul,(isometry_smul ℍ g).dist_eq,hTr,
      hf.dist_eq,Real.dist_eq,hP']
    rw [show s-(s+P) = -P by ring,abs_neg,abs_of_nonneg hP.le]
  have hNear' : dist y x ≤ (N : ℝ) := by
    rw [dist_comm]
    exact hNear
  have hHalf := sinh_displacement_le Γ.val.group u hu hu1 y x
  rw [hy] at hHalf
  have hNonneg : 0 ≤ Real.sinh (pslWaistLength a / 2) := by rw [hP']; positivity
  have hGrow := hHalf.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hNear') hNonneg)
  have hBound := generating_window_half_displacement_gap Γ N hGen hNC u hu hu1
  apply hBound.trans
  calc
    _ ≤ Real.exp (N : ℝ)*(Real.exp (N : ℝ)*Real.sinh (pslWaistLength a / 2)) :=
      mul_le_mul_of_nonneg_left hGrow (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← Real.exp_add, ← two_mul]

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap
