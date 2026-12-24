import Papers.WP.Proof.Topology.Annulus.JordanLoopNormalization
import Papers.WP.Proof.Topology.PlanarMarkedPointMotion
import Papers.WP.Proof.Geometry.HyperbolicCyclicPuncture
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.RelativeExterior
import Papers.WP.Proof.Topology.CompactSubsurfaceComplement.ConnectedRegionSides

/-! Straighten the actual essential attaching circle in its cyclic
quotient while retaining the missing point. Both complete complementary
sides are genuine half-cylinders with the exact shared closed boundary. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology Metric

namespace WP.V5.Stage1.SupportRelativeCandidate

open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive
open WP.Geometry.HyperbolicModel.Axial.CyclicCoordinates WP.Critical.ShortConfiguration

/-- A simple essential circle in the punctured plane is straightened to
one radial level by an actual homeomorphism of that same punctured plane. -/
theorem exists_essential_cylinder_coordinates (f : ClosedLoop PuncturedPlane)
    (hf : f.Simple) (hEssential : basedClass f ≠ 1) :
    ∃ E : PuncturedPlane ≃ₜ (ℝ × LoopCircle),
      E '' f.trace = {p | p.1 = 0} := by
  obtain ⟨J,hJ⟩ := exists_jordan_extension f hf
  have hp := puncture_inside_of_essential f J hJ hEssential
  let a : Unit → ℂ := fun _ => 0
  let b : Unit → ℂ := fun _ => J.symm 0
  obtain ⟨M,K,_,hK,hFix,hM⟩ := WP.Topology.PlanarMarkedPointMotion.exists_unit_disk_homeomorph_matching_marks
    ∅ finite_empty a b (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ => ⟨mem_ball_self zero_lt_one,notMem_empty _⟩)
    (fun _ => ⟨by simpa only [mem_ball,dist_zero_right] using hp,notMem_empty _⟩)
  let L := M.trans J
  have hL0 : L 0 = 0 := by
    change J (M 0) = 0
    rw [show M 0 = J.symm 0 from hM (),J.apply_symm_apply]
  have hNorm (z : UnitSphere) : L z.val = planeSphereMap f z := by
    have hOut : z.val ∉ K := by
      intro hz
      exact (mem_sphere_zero_iff_norm.mp z.property).not_lt
        (by simpa only [mem_ball,dist_zero_right] using (hK hz).1)
    change J (M z.val) = _
    rw [show M z.val = z.val from hFix hOut,hJ]
  let H : PuncturedPlane ≃ₜ PuncturedPlane := L.subtype (p := fun z => z ≠ 0)
    (q := fun z => z ≠ 0) (fun z => not_congr ⟨fun h => h ▸ hL0,fun h => L.injective (h.trans hL0.symm)⟩)
  let P : (ℝ × LoopCircle) ≃ₜ PuncturedPlane :=
    ((Homeomorph.refl ℝ).prodCongr loopCircleHomeomorphAddCircle).trans
      (cylinderPuncture 1 one_ne_zero)
  have hP (p : ℝ × LoopCircle) : ‖(P p).val‖ = Real.exp p.1 := by
    change ‖Real.exp p.1 •
      (AddCircle.homeomorphCircle one_ne_zero (loopCircleHomeomorphAddCircle p.2) : ℂ)‖ = _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Circle.norm_coe,mul_one]
  have hHG : H '' {p : PuncturedPlane | ‖p.val‖ = 1} = f.trace := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      let u : UnitSphere := ⟨q.val,mem_sphere_zero_iff_norm.mpr hq⟩
      obtain ⟨t,ht⟩ := Quot.exists_rep (circleDomain.symm u)
      refine ⟨t,Subtype.ext ?_⟩
      change (f.map t).val = L q.val
      rw [hNorm u]
      exact congrArg (fun a : LoopCircle => (f.circleMap a).val) ht
    · rintro ⟨t,rfl⟩
      let u := circleDomain (Quot.mk loopCircleEndpoint t)
      let q : PuncturedPlane := ⟨u.val,fun hz => by
        have hn := mem_sphere_zero_iff_norm.mp u.property
        norm_num [hz] at hn⟩
      refine ⟨q,mem_sphere_zero_iff_norm.mp u.property,Subtype.ext ?_⟩
      change L u.val = (f.map t).val
      rw [hNorm u]
      change (f.circleMap (circleDomain.symm u)).val = _
      rw [show circleDomain.symm u = Quot.mk loopCircleEndpoint t from circleDomain.symm_apply_apply _]
      rfl
  have hPG : P '' {p : ℝ × LoopCircle | p.1 = 0} = {p | ‖p.val‖ = 1} := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      change q.1 = 0 at hq
      change ‖(P q).val‖ = 1
      rw [hP,hq,Real.exp_zero]
    · intro hp'
      refine ⟨P.symm p,?_,P.apply_symm_apply p⟩
      change (P.symm p).1 = 0
      apply Real.exp_injective
      rw [←hP,P.apply_symm_apply,Real.exp_zero]
      exact hp'
  let E := H.symm.trans P.symm
  refine ⟨E,?_⟩
  have hAll : (P.trans H) '' {p : ℝ × LoopCircle | p.1 = 0} = f.trace := by
    change (H ∘ P) '' _ = _
    rw [image_comp,hPG,hHG]
  have hE : E = (P.trans H).symm := rfl
  rw [hE,←hAll]
  exact (P.trans H).symm_image_image _

/-- Transport the exact original relative cusp attachment along an
ambient homeomorphism. -/
theorem relativeCusp_image_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (V A : Set X) (h : RelativeCusp V A) : RelativeCusp (e '' V) (e '' A) := by
  obtain ⟨f,hf,hA⟩ := h
  let F := f.trans ((e.image (closure V)).trans (Homeomorph.setCongr (e.image_closure V)))
  have hF (a : LoopCircle × Ici (0 : ℝ)) : (F a).val = e (f a).val := rfl
  refine ⟨F,?_,?_⟩
  · change (fun a => (F a).val) '' _ = _
    rw [show (fun a => (F a).val) = e ∘ (fun a => (f a).val) from funext hF,image_comp,hf]
  · change range (fun z => (F (z,⟨0,by simp⟩)).val) = _
    rw [show (fun z => (F (z,⟨0,by simp⟩)).val) = e ∘ (fun z => (f (z,⟨0,by simp⟩)).val) from
      funext (fun z => hF (z,⟨0,by simp⟩)),range_comp,hA]

/-- The positive component of the standard cylinder minus its middle
circle carries the exact closed half-cylinder model. -/
theorem positive_cylinder_relativeCusp :
    RelativeCusp {p : ℝ × LoopCircle | 0 < p.1} {p : ℝ × LoopCircle | p.1 = 0} := by
  let V : Set (ℝ × LoopCircle) := {p | 0 < p.1}
  have hV : V = Ioi (0 : ℝ) ×ˢ (univ : Set LoopCircle) := by ext p; simp [V]
  have hCl : closure V = Ici (0 : ℝ) ×ˢ (univ : Set LoopCircle) := by
    rw [hV,closure_prod_eq,closure_Ioi,closure_univ]
  let e : (LoopCircle × Ici (0 : ℝ)) ≃ₜ closure V :=
    { toFun := fun p => ⟨(p.2.val,p.1),hCl.symm ▸ ⟨p.2.property,mem_univ _⟩⟩
      invFun := fun p => (p.val.2,⟨p.val.1,(show p.val ∈ Ici (0 : ℝ) ×ˢ (univ : Set LoopCircle)
        from hCl ▸ p.property).1⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext rfl)
      right_inv := fun p => Subtype.ext (Prod.ext rfl rfl)
      continuous_toFun := ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst).subtype_mk _
      continuous_invFun := (continuous_snd.comp continuous_subtype_val).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _) }
  refine ⟨e,?_,?_⟩
  · ext p
    constructor
    · rintro ⟨⟨t,s⟩,hs,rfl⟩
      exact hs
    · intro hp
      exact ⟨(p.2,⟨p.1,le_of_lt (show 0 < p.1 from hp)⟩),hp,rfl⟩
  · ext p
    constructor
    · rintro ⟨t,rfl⟩
      rfl
    · intro hp
      exact ⟨p.2,Prod.ext hp.symm rfl⟩

end WP.V5.Stage1.SupportRelativeCandidate
