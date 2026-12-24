import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FourHoledAbsoluteReciprocity
import Papers.WP.Proof.Geometry.FrameOrientation

/-! The absolute crossed-length derivatives do not depend on the
orientations in which the two actual period words are read. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking (physicalLength_conjugate physicalLength_inv)
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (quarterTurn_frameTranslation)
open WP.V5.RootedHolonomy.PositiveFrame (project)

private theorem same_or_inverse_word_frame
    {R : CofiniteSurfaceGroup} (rho : Representation R) (u v : Deck R.val)
    (P : SL(2, ℝ)) (hP : NormalizesImageAxis rho u P)
    (h : v = u ∨ v = u⁻¹) :
    ∃ F : SL(2, ℝ),
      rho.hom v = physicalAxisTranslation F (physicalLength (rho.hom u)) ∧
      ((∀ t : ℝ, physicalAxisTranslation F t = physicalAxisTranslation P t) ∨
        (∀ t : ℝ, physicalAxisTranslation F t = physicalAxisTranslation P (-t))) := by
  have hTurn (t : ℝ) :
      physicalAxisTranslation (P*quarterTurn) t = (physicalAxisTranslation P t)⁻¹ := by
    change project ((P*quarterTurn)*diagonal t*(P*quarterTurn)⁻¹) =
      (project (P*diagonal t*P⁻¹))⁻¹
    rw [quarterTurn_frameTranslation,map_inv]
  rcases h with rfl | rfl
  · exact ⟨P,hP.2,Or.inl (fun _ => rfl)⟩
  · refine ⟨P*quarterTurn,?_,Or.inr (fun t => (hTurn t).trans (twist_negative_parameter P t).symm)⟩
    rw [map_inv,hTurn,← hP.2]

private theorem signed_frame_derivative_absolute (u v : PSL2) (F P : SL(2, ℝ)) (d : ℝ)
    (hF : (∀ t : ℝ, physicalAxisTranslation F t = physicalAxisTranslation P t) ∨
      (∀ t : ℝ, physicalAxisTranslation F t = physicalAxisTranslation P (-t)))
    (h : HasDerivAt (fun t : ℝ => physicalLength
      (u*physicalAxisTranslation F t*v*(physicalAxisTranslation F t)⁻¹)) d 0) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength
      (u*physicalAxisTranslation P t*v*(physicalAxisTranslation P t)⁻¹)) k 0 ∧ |k| = |d| := by
  rcases hF with hf | hf
  · simpa only [hf] using (show ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength
      (u*physicalAxisTranslation F t*v*(physicalAxisTranslation F t)⁻¹)) k 0 ∧ |k| = |d| from
      ⟨d,h,rfl⟩)
  · exact ⟨-d,by simpa only [hf,neg_neg] using actual_physical_derivative_of_negative_parameter h,
      abs_neg d⟩

private theorem cyclic_word_length (u v : PSL2) : physicalLength (u*v) = physicalLength (v*u) := by
  rw [show u*v = u*(v*u)*u⁻¹ by group,physicalLength_conjugate]

private theorem same_or_inverse_word_length {R : CofiniteSurfaceGroup}
    (rho : Representation R) (u v : Deck R.val) (h : v = u ∨ v = u⁻¹) :
    physicalLength (rho.hom v) = physicalLength (rho.hom u) := by
  rcases h with rfl | rfl
  · rfl
  · rw [map_inv,physicalLength_inv]

theorem actual_four_holed_signed_period_twist_length_absolute_reciprocity
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} (D : CutSides a) (E : CutSides b)
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2, ℝ)) (hP : NormalizesImageAxis rho a.deck P) (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ F : SL(2, ℝ), SeparatingTwistRelation D rho (tauA t) F t)
    (hTwB : ∀ t : ℝ, ∃ F : SL(2, ℝ), SeparatingTwistRelation E rho (tauB t) F t)
    (x y z : Deck R.val)
    (hxy : x*y = a.deck ∨ x*y = a.deck⁻¹) (hyz : y*z = b.deck ∨ y*z = b.deck⁻¹)
    (hSidesA : (y ∈ componentStabilizer a D.left ∧ z ∈ componentStabilizer a D.right) ∨
      (y ∈ componentStabilizer a D.right ∧ z ∈ componentStabilizer a D.left))
    (hSidesB : (y ∈ componentStabilizer b E.left ∧ x ∈ componentStabilizer b E.right) ∨
      (y ∈ componentStabilizer b E.right ∧ x ∈ componentStabilizer b E.left)) :
    ∃ k m : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) m 0 ∧ |k| = |m| := by
  obtain ⟨F,hF,hSignF⟩ := same_or_inverse_word_frame rho a.deck (x*y) P hP hxy
  obtain ⟨G,hG,hSignG⟩ := same_or_inverse_word_frame rho b.deck (y*z) Q hQ hyz
  rw [map_mul] at hF hG
  obtain ⟨d,h₁,h₂⟩ := actual_four_holed_PSL_twist_length_reciprocity
    (rho.hom x) (rho.hom y) (rho.hom z) F G _ _ hP.1 hQ.1 hF hG
  have h₂' : HasDerivAt (fun t : ℝ => physicalLength
      (rho.hom y*physicalAxisTranslation G t*rho.hom x*(physicalAxisTranslation G t)⁻¹)) (-d) 0 := by
    convert h₂ using 1
    funext t
    have he := cyclic_word_length (rho.hom y)
      (physicalAxisTranslation G t*rho.hom x*(physicalAxisTranslation G t)⁻¹)
    simpa only [mul_assoc] using he
  obtain ⟨d₀,h₀,hD₀⟩ := signed_frame_derivative_absolute (rho.hom y) (rho.hom z) F P d hSignF h₁
  obtain ⟨d₁,h₁',hD₁⟩ := signed_frame_derivative_absolute (rho.hom y) (rho.hom x) G Q (-d) hSignG h₂'
  obtain ⟨k,hk,hK⟩ :=
    two_sided_physical_twist_derivative_absolute D rho tauA P hP hTwA y z hSidesA d₀ h₀
  obtain ⟨m,hm,hM⟩ :=
    two_sided_physical_twist_derivative_absolute E rho tauB Q hQ hTwB y x hSidesB d₁ h₁'
  have hLenA (t : ℝ) : physicalLength ((tauA t).hom (y*z)) = physicalLength ((tauA t).hom b.deck) :=
    same_or_inverse_word_length (tauA t) b.deck (y*z) hyz
  have hLenB (t : ℝ) : physicalLength ((tauB t).hom (y*x)) = physicalLength ((tauB t).hom a.deck) := by
    calc
      _ = physicalLength ((tauB t).hom (x*y)) := by rw [map_mul,map_mul,cyclic_word_length]
      _ = _ := same_or_inverse_word_length (tauB t) a.deck (x*y) hxy
  exact ⟨k,m,(funext hLenA) ▸ hk,(funext hLenB) ▸ hm,
    hK.trans (hD₀.trans ((abs_neg d).symm.trans (hD₁.symm.trans hM.symm)))⟩

#print axioms actual_four_holed_signed_period_twist_length_absolute_reciprocity

end WP.V5.BoundaryRelabelProposal
