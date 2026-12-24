import Papers.WP.Proof.Local.GenuineCutModuli.NativeChamberFermiCylinder
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualNativeCallerOpenCover
import Papers.WP.Proof.Geometry.ActualNativeCollarCover.ActualCallerRadialSign

/-! A closed actual Fermi half-cylinder is an inward collar of an
arbitrary original native cut chamber, with the literal physical cuff at zero. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function _root_.Topology
open scoped UpperHalfPlane MatrixGroups unitInterval

namespace WP.V5.Local.MarkedReference

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain FiniteCut
open WP.V5.Stage1.FermiCollar

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (F : Finset (Classes.Primitive Γ))
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection Γ ∘ (Classes.representative Γ c).axis)
    (Ico 0 (Classes.length Γ c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Γ c) (Classes.trace Γ d))
  (z : ℍ) (hz : z ∈ cutOpen Γ F)
  (i : BoundaryCutLift Γ F z)

local notation "D" => pieceGroup Γ F z
local notation "C" => pieceDomain Γ F z
local notation "X" => Space D C
local notation "ell" => Classes.length Γ i.val.1.val
local notation "E" => actualCutLiftFermiChart Γ i.val.1.val i.val.2
local notation "w" => Real.arsinh (1 / Real.sinh (ell / 2))
local notation "cyl" => nativeChamberFermiCylinder Γ F z i

include hs hd

/-- The same closed caller chooses one of the two full geometric radial halves. -/
theorem nativeChamber_exists_inward_radius (R : ℝ) (hR : 0 < R) (hWidth : R ≤ w) :
    ∃ a : ℝ, |a| = R ∧
      ∀ (r θ : ℝ), |r| ≤ R →
        ((E).symm (r,θ) ∈ C ↔ ∃ d : unitInterval, r = a * d.val) := by
  have hchoice := actual_lift_boundary_inward_half Γ F hs hd i.val.1.val i.val.1.property
    i.val.2 z i.property R hR hWidth
  have hmid (r : ℝ) : ((E) ((E).symm (r,0))).1 = r :=
    congrArg Prod.fst ((E).apply_symm_apply (r,0))
  rcases hchoice with ⟨hpt,hhalf⟩ | ⟨hpt,hhalf⟩
  · refine ⟨R,abs_of_pos hR,fun r θ hr => ⟨?_,?_⟩⟩
    · intro hin
      have hr0 := actual_closed_caller_radial_nonneg Γ F z i.val.1.val i.val.1.property
        i.val.2 _ hpt (by rw [hmid]; linarith) ((E).symm (r,θ)) hin
      rw [Homeomorph.apply_symm_apply] at hr0
      have hd : r / R ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hr0 hR.le,(div_le_one hR).mpr (abs_le.mp hr).2⟩
      refine ⟨⟨r / R,hd⟩,?_⟩
      change r = R * (r / R)
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hR.ne']
    · rintro ⟨d,hd⟩
      apply hhalf
      rw [hd]
      exact ⟨_,⟨⟨mul_nonneg hR.le d.property.1,
        mul_le_of_le_one_right hR.le d.property.2⟩,mem_univ _⟩,rfl⟩
  · refine ⟨-R,by rw [abs_neg,abs_of_pos hR],fun r θ hr => ⟨?_,?_⟩⟩
    · intro hin
      have hr0 := actual_closed_caller_radial_nonpos Γ F z i.val.1.val i.val.1.property
        i.val.2 _ hpt (by rw [hmid]; linarith) ((E).symm (r,θ)) hin
      rw [Homeomorph.apply_symm_apply] at hr0
      have hD : (-r) / R ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (neg_nonneg.mpr hr0) hR.le,(div_le_one hR).mpr (by linarith [(abs_le.mp hr).1])⟩
      refine ⟨⟨(-r) / R,hD⟩,?_⟩
      change r = (-R) * ((-r) / R)
      rw [neg_mul,← mul_div_assoc,mul_div_cancel_left₀ _ hR.ne',neg_neg]
    · rintro ⟨d,hd⟩
      apply hhalf
      rw [hd]
      have hn := mul_le_of_le_one_right hR.le d.property.2
      have hp := mul_nonneg hR.le d.property.1
      exact ⟨_,⟨⟨by rw [neg_mul]; linarith,by rw [neg_mul]; linarith⟩,mem_univ _⟩,rfl⟩

include hz

/-- A closed inward collar and its strictly inner relatively open collar in
the literal native closed surface. Its zero edge is the primitive Fermi axis. -/
theorem nativeChamber_exists_inward_collar (R : ℝ) (hR : 0 < R) (hWidth : R < w) :
    ∃ (A U : Set X) (b : AddCircle ell × unitInterval ≃ₜ A),
      IsClosed A ∧ IsOpen U ∧
      U ⊆ A ∧
      (∀ p : AddCircle ell × unitInterval,
        (b p).val ∈ U ↔ p.2.val < 1) ∧
      (∀ t : ℝ, (b ((t : AddCircle ell),0)).val.val =
        OrbitSurface.projection D ((E).symm (0,t / ell))) ∧
      (∀ x ∈ A, x.val ∈ OrbitSurface.projection D ''
        ((E).symm '' {q : ClassicalTargets.Plane | |q.1| ≤ R})) := by
  let : Fact (0 < ell) := ⟨(Classes.representative Γ i.val.1.val).period_pos⟩
  obtain ⟨a,ha,hHalf⟩ := nativeChamber_exists_inward_radius Γ F hs hd z i R hR hWidth.le
  have ha0 : a ≠ 0 := by
    intro he
    rw [he,abs_zero] at ha
    exact hR.ne' ha.symm
  have hRBound (d : unitInterval) : |a * d.val| ≤ R := by
    rw [abs_mul,ha,abs_of_nonneg d.property.1]
    exact mul_le_of_le_one_right hR.le d.property.2
  have hMem (r θ : ℝ) : OrbitSurface.projection D ((E).symm (r,θ)) ∈ imageDomain D C ↔
      (E).symm (r,θ) ∈ C := by
    change (E).symm (r,θ) ∈ OrbitSurface.projection D ⁻¹' imageDomain D C ↔ _
    rw [preimage_imageDomain D C (pieceDomain_invariant Γ F z)]
  let f (p : AddCircle ell × unitInterval) : X :=
    ⟨cyl (a * p.2.val,p.1),by
      obtain ⟨t,ht⟩ := QuotientAddGroup.mk_surjective p.1
      rw [← ht,nativeChamberFermiCylinder_apply Γ F hs hd z hz i]
      exact (hMem _ _).mpr ((hHalf _ _ (hRBound _)).mpr ⟨p.2,rfl⟩)⟩
  have hf : Continuous f := ((nativeChamberFermiCylinder_continuous Γ F hs hd z hz i).comp
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)).subtype_mk _
  have hInj : Injective f := by
    rintro ⟨x,d⟩ ⟨y,u⟩ he
    have he₀ : cyl (a * d.val,x) = cyl (a * u.val,y) := congrArg Subtype.val he
    have hp := nativeChamberFermiCylinder_band_injOn Γ F hs hd z hz i R hWidth
      (hRBound d) (hRBound u) he₀
    have hr : a * d.val = a * u.val := congrArg Prod.fst hp
    exact Prod.ext (congrArg Prod.snd hp) (Subtype.ext (mul_left_cancel₀ ha0 hr))
  let A := range f
  let U : Set X := Subtype.val ⁻¹' (OrbitSurface.projection D ''
        ((E).symm '' {q : ClassicalTargets.Plane | |q.1| < R}))
  let b : AddCircle ell × unitInterval ≃ₜ A := (hf.isClosedEmbedding hInj).isEmbedding.toHomeomorph
  have hOpen : IsOpen U := (actual_native_tube_image_isOpen Γ F z i.val.1.val i.val.2 R).preimage
    continuous_subtype_val
  have hTube : (OrbitSurface.projection D '' ((E).symm '' {q : ClassicalTargets.Plane | |q.1| < R})) =
      cyl '' {q | |q.1| < R} := by
    symm
    exact nativeChamberFermiCylinder_image_radialSet Γ F hs hd z hz i {r | |r| < R}
  have hTubeClosed : cyl '' {q | |q.1| ≤ R} =
      OrbitSurface.projection D '' ((E).symm '' {q : ClassicalTargets.Plane | |q.1| ≤ R}) :=
    nativeChamberFermiCylinder_image_radialSet Γ F hs hd z hz i {r | |r| ≤ R}
  have hUImage (x : X) : x ∈ U ↔ x.val ∈ cyl '' {q | |q.1| < R} := by
    change x.val ∈ OrbitSurface.projection D '' ((E).symm ''
      {q : ClassicalTargets.Plane | |q.1| < R}) ↔ _
    rw [hTube]
  refine ⟨A,U,b,(isCompact_range hf).isClosed,hOpen,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨⟨r,t⟩,hr,he⟩ := (hUImage x).mp hx
    obtain ⟨s,rfl⟩ := QuotientAddGroup.mk_surjective t
    have hr' : |r| ≤ R := (show |r| < R from hr).le
    have hX : (E).symm (r,s / ell) ∈ C := by
      apply (hMem _ _).mp
      rw [← nativeChamberFermiCylinder_apply Γ F hs hd z hz i, he]
      exact x.property
    obtain ⟨d,hd⟩ := (hHalf _ _ hr').mp hX
    refine ⟨((s : AddCircle ell),d),Subtype.ext ?_⟩
    change cyl (a * d.val,(s : AddCircle ell)) = x.val
    rwa [← hd]
  · intro p
    change f p ∈ U ↔ p.2.val < 1
    rw [hUImage]
    have hAbs : |a * p.2.val| = R * p.2.val := by
      rw [abs_mul,ha,abs_of_nonneg p.2.property.1]
    constructor
    · rintro ⟨q,hQ,hEq⟩
      have hRad := nativeChamberFermiCylinder_band_injOn Γ F hs hd z hz i R hWidth
        (show |q.1| ≤ R from (show |q.1| < R from hQ).le) (hRBound _) hEq
      rw [hRad] at hQ
      change |a * p.2.val| < R at hQ
      rw [hAbs] at hQ
      exact (mul_lt_mul_iff_right₀ hR).mp (by simpa only [mul_one,mul_comm] using hQ)
    · intro hp
      exact ⟨(a * p.2.val,p.1),by
        change |a * p.2.val| < R
        rw [hAbs]
        simpa only [mul_one] using mul_lt_mul_of_pos_left hp hR,rfl⟩
  · intro t
    change cyl (a * (0 : unitInterval).val,(t : AddCircle ell)) = _
    rw [show (0 : unitInterval).val = 0 from rfl,mul_zero,
      nativeChamberFermiCylinder_apply Γ F hs hd z hz i]
  · rintro _ ⟨p,rfl⟩
    rw [← hTubeClosed]
    exact ⟨(a * p.2.val,p.1),hRBound _,rfl⟩

end WP.V5.Local.MarkedReference
