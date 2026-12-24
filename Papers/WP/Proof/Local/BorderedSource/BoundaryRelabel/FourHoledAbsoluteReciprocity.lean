import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAxialReciprocity
import Papers.WP.Proof.Local.CoreMarking.Geometry

/-! Either physical side can carry the shared word. Reversing which side
is conjugated changes only the sign of the crossed-length derivative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Function Filter Asymptotics
open scoped UpperHalfPlane MatrixGroups Topology

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking (physicalLength_conjugate)
open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar (diagonal_inv)
open WP.V5.RootedHolonomy.PositiveFrame (project)

theorem twist_negative_parameter (P : SL(2, ℝ)) (t : ℝ) :
    physicalAxisTranslation P (-t) = (physicalAxisTranslation P t)⁻¹ := by
  change project (P*diagonal (-t)*P⁻¹) = (project (P*diagonal t*P⁻¹))⁻¹
  rw [← map_inv,← diagonal_inv]
  congr 1
  group

theorem actual_physical_derivative_of_negative_parameter {f : ℝ → ℝ} {d : ℝ}
    (h : HasDerivAt f d 0) : HasDerivAt (fun t : ℝ => f (-t)) (-d) 0 := by
  have hNeg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt,neg_zero] using
      (continuous_neg.continuousAt : ContinuousAt (fun t : ℝ => -t) 0)
  have hO : (fun t : ℝ => -t-0) =O[𝓝 0] (fun t : ℝ => t-0) := by
    apply IsBigO.of_bound 1
    exact Eventually.of_forall (fun t => by simp only [sub_zero,norm_neg,one_mul,le_refl])
  have h' := (h.isLittleO.comp_tendsto hNeg).trans_isBigO hO
  change (fun t : ℝ => f (-t) - f 0 - ((-t)-0) • d) =o[𝓝 0] (fun t : ℝ => t-0) at h'
  apply HasDerivAt.of_isLittleO
  simpa only [neg_zero,sub_zero,smul_eq_mul,neg_mul,mul_neg] using h'

theorem two_sided_physical_twist_derivative_absolute
    {R : CofiniteSurfaceGroup} {a : PSLAxis R.val} (D : CutSides a)
    (rho : Representation R) (tau : ℝ → Representation R)
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho a.deck P)
    (hTw : ∀ t, ∃ F : SL(2, ℝ), SeparatingTwistRelation D rho (tau t) F t)
    (y z : Deck R.val)
    (hSides : (y ∈ componentStabilizer a D.left ∧ z ∈ componentStabilizer a D.right) ∨
      (y ∈ componentStabilizer a D.right ∧ z ∈ componentStabilizer a D.left))
    (d : ℝ) (hd : HasDerivAt (fun t : ℝ => physicalLength
      (rho.hom y * physicalAxisTranslation P t * rho.hom z * (physicalAxisTranslation P t)⁻¹)) d 0) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength ((tau t).hom (y*z))) k 0 ∧ |k| = |d| := by
  let C := physicalAxisTranslation P
  let G (t : ℝ) := physicalLength (rho.hom y * C t * rho.hom z * (C t)⁻¹)
  have hTranslation {F : SL(2, ℝ)} {t : ℝ} (hF : SeparatingTwistRelation D rho (tau t) F t) :
      physicalAxisTranslation F t = C t :=
    actual_twist_translation_eq_of_normalizations F P _ hP.1 (hF.1.2.symm.trans hP.2) t
  rcases hSides with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · have hCurve (t : ℝ) : physicalLength ((tau t).hom (y*z)) = G t := by
      obtain ⟨F,hF⟩ := hTw t
      have hY := hF.2.1 (⟨y,hy⟩ : componentStabilizer a D.left)
      have hZ := hF.2.2 (⟨z,hz⟩ : componentStabilizer a D.right)
      change (tau t).hom y = rho.hom y at hY
      change (tau t).hom z = physicalAxisTranslation F t*rho.hom z*(physicalAxisTranslation F t)⁻¹ at hZ
      change physicalLength ((tau t).hom (y*z)) = _
      rw [map_mul,hY,hZ,hTranslation hF]
      dsimp [G]
      simp only [mul_assoc]
    exact ⟨d,(funext hCurve).symm ▸ hd,rfl⟩
  · have hCurve (t : ℝ) : physicalLength ((tau t).hom (y*z)) = G (-t) := by
      obtain ⟨F,hF⟩ := hTw t
      have hY := hF.2.2 (⟨y,hy⟩ : componentStabilizer a D.right)
      have hZ := hF.2.1 (⟨z,hz⟩ : componentStabilizer a D.left)
      change (tau t).hom y = physicalAxisTranslation F t*rho.hom y*(physicalAxisTranslation F t)⁻¹ at hY
      change (tau t).hom z = rho.hom z at hZ
      rw [map_mul,hY,hZ,hTranslation hF]
      have hSwap :
          C t*rho.hom y*(C t)⁻¹*rho.hom z =
            C t*(rho.hom y*(C t)⁻¹*rho.hom z*C t)*(C t)⁻¹ := by group
      change physicalLength (C t*rho.hom y*(C t)⁻¹*rho.hom z) = _
      rw [hSwap,physicalLength_conjugate]
      dsimp [G,C]
      rw [twist_negative_parameter,inv_inv]
    exact ⟨-d,(funext hCurve).symm ▸ actual_physical_derivative_of_negative_parameter hd,abs_neg d⟩

theorem actual_four_holed_twist_length_absolute_reciprocity
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} (D : CutSides a) (E : CutSides b)
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2, ℝ)) (hP : NormalizesImageAxis rho a.deck P) (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ F : SL(2, ℝ), SeparatingTwistRelation D rho (tauA t) F t)
    (hTwB : ∀ t : ℝ, ∃ F : SL(2, ℝ), SeparatingTwistRelation E rho (tauB t) F t)
    (x y z : Deck R.val) (hxy : x*y = a.deck) (hyz : y*z = b.deck)
    (hSidesA : (y ∈ componentStabilizer a D.left ∧ z ∈ componentStabilizer a D.right) ∨
      (y ∈ componentStabilizer a D.right ∧ z ∈ componentStabilizer a D.left))
    (hSidesB : (y ∈ componentStabilizer b E.left ∧ x ∈ componentStabilizer b E.right) ∨
      (y ∈ componentStabilizer b E.right ∧ x ∈ componentStabilizer b E.left)) :
    ∃ k m : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) m 0 ∧ |k| = |m| := by
  have hA : rho.hom x*rho.hom y = physicalAxisTranslation P (physicalLength (rho.hom a.deck)) := by
    rw [← map_mul,hxy]
    exact hP.2
  have hB : rho.hom y*rho.hom z = physicalAxisTranslation Q (physicalLength (rho.hom b.deck)) := by
    rw [← map_mul,hyz]
    exact hQ.2
  obtain ⟨d,h₁,h₂⟩ := actual_four_holed_PSL_twist_length_reciprocity
    (rho.hom x) (rho.hom y) (rho.hom z) P Q _ _ hP.1 hQ.1 hA hB
  have hFlip (u v : PSL2) : physicalLength (u*v) = physicalLength (v*u) := by
    rw [show u*v = u*(v*u)*u⁻¹ by group,physicalLength_conjugate]
  have h₂' : HasDerivAt (fun t : ℝ => physicalLength
      (rho.hom y*physicalAxisTranslation Q t*rho.hom x*(physicalAxisTranslation Q t)⁻¹)) (-d) 0 := by
    convert h₂ using 1
    funext t
    have he := hFlip (rho.hom y) (physicalAxisTranslation Q t*rho.hom x*(physicalAxisTranslation Q t)⁻¹)
    simpa only [mul_assoc] using he
  obtain ⟨k,hk,hAbsK⟩ :=
    two_sided_physical_twist_derivative_absolute D rho tauA P hP hTwA y z hSidesA d h₁
  obtain ⟨m,hm,hAbsM⟩ :=
    two_sided_physical_twist_derivative_absolute E rho tauB Q hQ hTwB y x hSidesB (-d) h₂'
  have hLen (t : ℝ) : physicalLength ((tauB t).hom a.deck) = physicalLength ((tauB t).hom (y*x)) := by
    rw [← hxy,map_mul,map_mul,hFlip]
  exact ⟨k,m,hyz ▸ hk,(funext hLen).symm ▸ hm,hAbsK.trans ((abs_neg d).symm.trans hAbsM.symm)⟩

#print axioms actual_four_holed_twist_length_absolute_reciprocity

end WP.V5.BoundaryRelabelProposal
