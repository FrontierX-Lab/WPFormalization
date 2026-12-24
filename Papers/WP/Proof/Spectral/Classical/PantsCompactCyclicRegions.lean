import Papers.WP.Proof.Spectral.Classical.ActualCyclicAmbientMonodromy
import Papers.WP.Proof.Local.WeilPetersson.ReferencePants
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion
import Papers.WP.Proof.Topology.Clutching.PuncturedLoopClassification

/-! Compact planar regions have cyclic ambient image when two relevant marks share a complement component. -/

noncomputable section

open Function Metric Set Topology

namespace WP.V5.Spectral.Classical

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.ComplexPhaseHomotopy
open WP.V5.Stage1.CyclicFaces WP.Topology.PlanarMarkedPointMotion

private abbrev TwicePunctured (a b : ℂ) := {z : ℂ // z ≠ a ∧ z ≠ b}

private def puncturedBallHomeomorph (b : ℂ) (r : ℝ) (hr : 0 < r) :
    PuncturedComplex ≃ₜ (ball b r \ {b} : Set ℂ) := by
  let f : OpenPartialHomeomorph ℂ ℂ := OpenPartialHomeomorph.univBall b r
  let source : ℂ ≃ₜ f.source := (Homeomorph.Set.univ ℂ).symm.trans
    (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_source b r).symm)
  let target : f.target ≃ₜ ball b r := Homeomorph.setCongr
    (OpenPartialHomeomorph.univBall_target b hr)
  let e := source.trans (f.toHomeomorphSourceTarget.trans target)
  have he0 : (e 0).val = b := OpenPartialHomeomorph.univBall_apply_zero b r
  have he (z : ℂ) : z ≠ 0 ↔ (e z).val ≠ b := by
    constructor
    · intro hz h
      exact hz (e.injective (Subtype.ext (h.trans he0.symm)))
    · intro hz h
      exact hz (h.symm ▸ he0)
  refine (e.subtype (q := fun z => z.val ≠ b) he).trans ?_
  exact {
    toFun := fun z => ⟨z.val.val,z.val.property,z.property⟩
    invFun := fun z => ⟨⟨z.val,z.property.1⟩,z.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

private def exteriorBallHomeomorph (b : ℂ) (r : ℝ) (hr : 0 < r) :
    {z : ℂ // r < dist z b} ≃ₜ (ball (0 : ℂ) r⁻¹ \ {0} : Set ℂ) := by
  have hDiff (x : {z : ℂ // r < dist z b}) : (x.val - b) ≠ 0 := by
    have hNorm : 0 < ‖x.val - b‖ := by rw [← dist_eq_norm]; exact hr.trans x.property
    exact norm_pos_iff.mp hNorm
  have hTo (x : {z : ℂ // r < dist z b}) : (x.val - b)⁻¹ ∈ ball (0 : ℂ) r⁻¹ \ {0} := by
    refine ⟨?_,inv_ne_zero (hDiff x)⟩
    rw [mem_ball,dist_zero_right,norm_inv,← dist_eq_norm]
    exact (inv_lt_inv₀ (hr.trans x.property) hr).mpr x.property
  have hFrom (x : (ball (0 : ℂ) r⁻¹ \ {0} : Set ℂ)) : r < dist (b + x.val⁻¹) b := by
    have hPos : 0 < ‖x.val‖ := norm_pos_iff.mpr x.property.2
    have hx : ‖x.val‖ < r⁻¹ := by simpa only [mem_ball,dist_zero_right] using x.property.1
    rw [dist_eq_norm,add_sub_cancel_left,norm_inv]
    have hh := (inv_lt_inv₀ (inv_pos.mpr hr) hPos).mpr hx
    rwa [inv_inv] at hh
  exact {
    toFun := fun x => ⟨(x.val - b)⁻¹,hTo x⟩
    invFun := fun x => ⟨b + x.val⁻¹,hFrom x⟩
    left_inv := fun x => Subtype.ext (by simp)
    right_inv := fun x => Subtype.ext (by simp)
    continuous_toFun := ((continuous_subtype_val.sub continuous_const).inv₀ hDiff).subtype_mk _
    continuous_invFun :=
      (continuous_const.add (continuous_subtype_val.inv₀ fun x => x.property.2)).subtype_mk _ }

private theorem cyclic_puncturedComplex_fundamentalGroup (z : PuncturedComplex) :
    IsCyclic (FundamentalGroup PuncturedComplex z) := by
  let : PathConnectedSpace PuncturedComplex :=
    (unitsHomeomorphNeZero (G₀ := ℂ)).surjective.pathConnectedSpace
      (unitsHomeomorphNeZero (G₀ := ℂ)).continuous
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected nonzeroOne z).isCyclic.mp
    (puncturedFundamentalGroupEquiv.isCyclic.mpr inferInstance)

private theorem cyclicAmbientImage_of_container_after_move
    (S : Set PantsInterior) (x : S) (e : ℂ ≃ₜ ℂ) (A : Set ℂ)
    (hFix : ∀ z ∈ S, e z.val = z.val)
    (hA : ∀ z ∈ A, z ≠ e 0 ∧ z ≠ e 1)
    (hSub : ∀ z ∈ S, z.val ∈ A)
    (hHomeo : PuncturedComplex ≃ₜ A) :
    IsCyclic (ambientFundamentalGroupImage S x) := by
  let eP : PantsInterior ≃ₜ TwicePunctured (e 0) (e 1) :=
    e.subtype (fun z => ⟨fun h => ⟨e.injective.ne h.1,e.injective.ne h.2⟩,
      fun h => ⟨fun h' => h.1 (congrArg e h'),fun h' => h.2 (congrArg e h')⟩⟩)
  let A' : Set (TwicePunctured (e 0) (e 1)) := {z | z.val ∈ A}
  have hA' : eP '' S ⊆ A' := by
    rintro _ ⟨z,hz,rfl⟩
    change e z.val ∈ A
    rw [hFix z hz]
    exact hSub z hz
  let a : A ≃ₜ A' := {
    toFun := fun z => ⟨⟨z.val,hA z.val z.property⟩,z.property⟩
    invFun := fun z => ⟨z.val.val,z.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
    continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hCyclic (y : A') : IsCyclic (FundamentalGroup A' y) :=
    cyclic_fundamentalGroup_of_homotopyEquiv (hHomeo.trans a).symm.toHomotopyEquiv
      cyclic_puncturedComplex_fundamentalGroup y
  exact cyclicAmbientImage_of_homeomorph_image eP S x
    (ambientFundamentalGroupImage_isCyclic_of_subset hA' _ (hCyclic _))

private theorem allowed_punctures (e : ℂ ≃ₜ ℂ) (a b z : ℂ)
    (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) (ha : z ≠ e a) (hb : z ≠ e b) :
    z ≠ e 0 ∧ z ≠ e 1 := by
  rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨ha,hb⟩
  · exact ⟨hb,ha⟩

/-- When the two finite punctures lie in one complement component, the
compact test region has cyclic image in the actual pants fundamental group. -/
theorem pants_ambientImage_isCyclic_of_shared_finite_puncture_component
    (S : Set PantsInterior) (x : S) (hK : IsCompact (Subtype.val '' S : Set ℂ))
    (hComp : (0 : ℂ) ∈ connectedComponentIn ((Subtype.val '' S : Set ℂ)ᶜ) 1) :
    IsCyclic (ambientFundamentalGroupImage S x) := by
  let K : Set ℂ := Subtype.val '' S
  let U := connectedComponentIn Kᶜ (1 : ℂ)
  have hOneK : (1 : ℂ) ∉ K := by rintro ⟨z,_,hz⟩; exact z.property.2 hz
  have hOne : (1 : ℂ) ∈ U := mem_connectedComponentIn hOneK
  have hU : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨r,hr,hrU⟩ := Metric.isOpen_iff.mp hU (1 : ℂ) hOne
  let R := r / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let b := (1 : ℂ)
  let t : ℂ := b + ((R / 2 : ℝ) : ℂ)
  have htNorm : dist t b = R / 2 := by
    rw [dist_eq_norm, show t - b = ((R / 2 : ℝ) : ℂ) from add_sub_cancel_left b _,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hR.le (by norm_num))]
  have htSmall : dist t b < R := by rw [htNorm]; linarith
  have htNe : t ≠ b := by
    intro h
    rw [h,dist_self] at htNorm
    linarith
  have htU : t ∈ U := hrU (show t ∈ ball b r from
    (mem_ball.mpr (htSmall.trans (by dsimp [R]; linarith))))
  obtain ⟨e,hFix,hE0⟩ := exists_supported_point_move_avoiding_singleton U hU
    isPreconnected_connectedComponentIn b
    (show (0 : ℂ) ∈ U \ {b} from ⟨hComp,by norm_num [b]⟩) ⟨htU,htNe⟩
  have hEb : e b = b := hFix (fun h => h.2 (mem_singleton b))
  let A : Set ℂ := {z | R < dist z b}
  have hA (z : ℂ) (hz : z ∈ A) : z ≠ e 0 ∧ z ≠ e 1 := by
    change R < dist z b at hz
    have h1 : e 1 = b := hEb
    rw [hE0,h1]
    constructor
    · intro h
      rw [h] at hz
      exact lt_asymm hz htSmall
    · intro h
      rw [h,dist_self] at hz
      exact (not_lt_of_ge hR.le) hz
  have hFixS (z : PantsInterior) (hz : z ∈ S) : e z.val = z.val :=
    hFix (fun h => (connectedComponentIn_subset Kᶜ b h.1) (mem_image_of_mem Subtype.val hz))
  have hSub (z : PantsInterior) (hz : z ∈ S) : z.val ∈ A := by
    change R < dist z.val b
    have hN : z.val ∉ ball b r := fun hb =>
      connectedComponentIn_subset Kᶜ b (hrU hb) (mem_image_of_mem Subtype.val hz)
    exact (show R < r from by dsimp [R]; linarith).trans_le (le_of_not_gt hN)
  exact cyclicAmbientImage_of_container_after_move S x e A hFixS hA hSub
    ((puncturedBallHomeomorph 0 R⁻¹ (inv_pos.mpr hR)).trans (exteriorBallHomeomorph b R hR).symm)

/-- If one finite puncture shares a complement component with a point beyond
a disk containing the region, the original ambient group image is cyclic. -/
theorem pants_ambientImage_isCyclic_of_shared_exterior_component
    (S : Set PantsInterior) (x : S) (hK : IsCompact (Subtype.val '' S : Set ℂ))
    (a b z : ℂ) (hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0))
    (r : ℝ) (hr : 0 < r)
    (hIn : ∀ p ∈ S, dist p.val b < r) (hOut : r < dist z b)
    (hComp : a ∈ connectedComponentIn ((Subtype.val '' S : Set ℂ)ᶜ) z) :
    IsCyclic (ambientFundamentalGroupImage S x) := by
  let K : Set ℂ := Subtype.val '' S
  let U := connectedComponentIn Kᶜ z
  have hzK : z ∉ K := by rintro ⟨p,hp,rfl⟩; exact lt_asymm (hIn p hp) hOut
  have hzU : z ∈ U := mem_connectedComponentIn hzK
  have hU : IsOpen U := hK.isClosed.isOpen_compl.connectedComponentIn
  have habNe : a ≠ b := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  have hzb : z ≠ b := by intro he; rw [he,dist_self] at hOut; exact (not_lt_of_ge hr.le) hOut
  obtain ⟨e,hFix,ha⟩ := exists_supported_point_move_avoiding_singleton U hU
    isPreconnected_connectedComponentIn b ⟨hComp,habNe⟩ ⟨hzU,hzb⟩
  have hb : e b = b := hFix (fun h => h.2 (mem_singleton b))
  let A : Set ℂ := ball b r \ {b}
  have hA (q : ℂ) (hq : q ∈ A) : q ≠ e 0 ∧ q ≠ e 1 := by
    have hqa : q ≠ e a := by rw [ha]; intro h; exact lt_asymm (h ▸ hq.1) hOut
    have hqb : q ≠ e b := by rw [hb]; exact hq.2
    exact allowed_punctures e a b q hab hqa hqb
  have hFixS (p : PantsInterior) (hp : p ∈ S) : e p.val = p.val :=
    hFix (fun h => (connectedComponentIn_subset Kᶜ z h.1) (mem_image_of_mem Subtype.val hp))
  have hSub (p : PantsInterior) (hp : p ∈ S) : p.val ∈ A := by
    refine ⟨hIn p hp,?_⟩
    rcases hab with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact p.property.2
    · exact p.property.1
  exact cyclicAmbientImage_of_container_after_move S x e A hFixS hA hSub
    (puncturedBallHomeomorph b r hr)

end WP.V5.Spectral.Classical
