import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.SeparatingTwistTraceDerivative
import Papers.WP.Proof.Local.BorderedWP.Coordinates
import Papers.WP.Proof.Geometry.CollarEndpointMatrix
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.PhysicalTwistWordVariation

/-! For the two crossing curves in a four-holed-sphere word model,
the two physical length derivatives are opposite by cyclicity of the
actual matrix trace. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open scoped MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val)

private theorem twice_crossing_trace_difference (U V : SL(2,ℝ)) (L : ℝ) :
    Matrix.trace (diagonal L * V * U : SL(2,ℝ)).val -
      Matrix.trace (diagonal L * U * V : SL(2,ℝ)).val =
      2 * Real.sinh (L/2) * (U 1 0 * V 0 1 - U 0 1 * V 1 0) := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.trace_fin_two,diagonal_val]
  simp [Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Real.sinh_eq,Real.exp_neg]
  ring

private theorem trace_framed_twice_crossing_difference (P U V : SL(2,ℝ)) (L : ℝ) :
    let A := P * diagonal L * P⁻¹
    let U₀ := P⁻¹ * U * P
    let V₀ := P⁻¹ * V * P
    Matrix.trace (A * V * U : SL(2,ℝ)).val - Matrix.trace (A * U * V : SL(2,ℝ)).val =
      2 * Real.sinh (L/2) * (U₀ 1 0 * V₀ 0 1 - U₀ 0 1 * V₀ 1 0) := by
  let A := P * diagonal L * P⁻¹
  let U₀ := P⁻¹ * U * P
  let V₀ := P⁻¹ * V * P
  have h₁ : A * V * U = P * (diagonal L * V₀ * U₀) * P⁻¹ := by dsimp [A,U₀,V₀]; group
  have h₂ : A * U * V = P * (diagonal L * U₀ * V₀) * P⁻¹ := by dsimp [A,U₀,V₀]; group
  change Matrix.trace (A * V * U : SL(2,ℝ)).val -
    Matrix.trace (A * U * V : SL(2,ℝ)).val = _
  rw [h₁,h₂,trace_conjugate,trace_conjugate]
  exact twice_crossing_trace_difference U₀ V₀ L

/-- The actual physical trace derivative of conjugating the second factor
has two contributions. Their subtraction uses the original ordered
boundary factors and the actual normalized axial generator. -/
theorem hasDerivAt_framed_twice_crossing_length
    (P U V : SL(2,ℝ)) (L : ℝ) (hL : 0 < L)
    (hUV : 2 < Matrix.trace (U*V : SL(2,ℝ)).val) :
    let A := P * diagonal L * P⁻¹
    HasDerivAt (fun t : ℝ =>
        translationLength (U * (P * diagonal t * P⁻¹) * V * (P * diagonal t * P⁻¹)⁻¹))
      ((Matrix.trace (A * V * U : SL(2,ℝ)).val - Matrix.trace (A * U * V : SL(2,ℝ)).val) /
        (2 * Real.sinh (L/2) * Real.sinh (translationLength (U*V)/2))) 0 := by
  let A := P * diagonal L * P⁻¹
  let U₀ := P⁻¹ * U * P
  let V₀ := P⁻¹ * V * P
  have h₀ : U₀*V₀ = P⁻¹ * (U*V) * (P⁻¹)⁻¹ := by dsimp [U₀,V₀]; group
  have hTr : Matrix.trace (U₀*V₀ : SL(2,ℝ)).val = Matrix.trace (U*V : SL(2,ℝ)).val := by
    rw [h₀,trace_conjugate]
  have hLen : translationLength (U₀*V₀) = translationLength (U*V) := by
    rw [h₀,translationLength_conjugate]
  have hPos : 0 < Matrix.trace (U₀*V₀ : SL(2,ℝ)).val := by rw [hTr]; linarith
  have hHyp : 2 < |Matrix.trace (U₀*V₀ : SL(2,ℝ)).val| := by rwa [abs_of_pos hPos,hTr]
  have h := hasDerivAt_translationLength_twiceCrossingHolonomy U₀ V₀ hHyp
  change HasDerivAt (fun t : ℝ => translationLength (U₀*diagonal t*V₀*(diagonal t)⁻¹)) _ 0 at h
  rw [sign_pos hPos] at h
  simp only [SignType.coe_one,one_mul,hLen] at h
  have he : (fun t : ℝ => translationLength (U * (P*diagonal t*P⁻¹) * V * (P*diagonal t*P⁻¹)⁻¹)) =
      (fun t : ℝ => translationLength (U₀ * diagonal t * V₀ * (diagonal t)⁻¹)) := by
    funext t
    have h' : U * (P*diagonal t*P⁻¹) * V * (P*diagonal t*P⁻¹)⁻¹ =
      P * (U₀ * diagonal t * V₀ * (diagonal t)⁻¹) * P⁻¹ := by dsimp [U₀,V₀]; group
    rw [h',translationLength_conjugate]
  change HasDerivAt _ ((Matrix.trace (A * V * U : SL(2,ℝ)).val -
    Matrix.trace (A * U * V : SL(2,ℝ)).val) / _) 0
  rw [he,trace_framed_twice_crossing_difference P U V L]
  have hd : Real.sinh (L/2) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (half_pos hL))
  convert h using 1
  field_simp
  rfl

/-- For the literal words (xy) and (yz) in the four-boundary model,
the two real length derivatives for the crossed physical twists have
opposite signs, on the same triple of boundary holonomies. -/
theorem actual_four_holed_twist_length_reciprocity
    (X Y Z P Q : SL(2,ℝ)) (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hA : X*Y = P * diagonal L * P⁻¹) (hB : Y*Z = Q * diagonal M * Q⁻¹) :
    ∃ k : ℝ,
      HasDerivAt (fun t : ℝ =>
          translationLength (Y * (P * diagonal t * P⁻¹) * Z * (P * diagonal t * P⁻¹)⁻¹))
        k 0 ∧
      HasDerivAt (fun t : ℝ =>
          translationLength ((Q * diagonal t * Q⁻¹) * X * (Q * diagonal t * Q⁻¹)⁻¹ * Y))
        (-k) 0 := by
  have hLenA : translationLength (X*Y) = L := by
    rw [hA,translationLength_conjugate_diagonal,abs_of_pos hL]
  have hLenB : translationLength (Y*Z) = M := by
    rw [hB,translationLength_conjugate_diagonal,abs_of_pos hM]
  have hLenA' : translationLength (Y*X) = L := by
    rw [show Y*X = Y*(X*Y)*Y⁻¹ by group,translationLength_conjugate,hLenA]
  have hTrB : 2 < Matrix.trace (Y*Z : SL(2,ℝ)).val := by
    rw [hB,trace_conjugate,trace_diagonal]
    have := Real.one_lt_cosh.mpr (ne_of_gt (half_pos hM))
    linarith
  have hTrA' : 2 < Matrix.trace (Y*X : SL(2,ℝ)).val := by
    rw [show Y*X = Y*(X*Y)*Y⁻¹ by group,trace_conjugate,hA,trace_conjugate,trace_diagonal]
    have := Real.one_lt_cosh.mpr (ne_of_gt (half_pos hL))
    linarith
  have hForward := hasDerivAt_framed_twice_crossing_length P Y Z L hL hTrB
  have hBack := hasDerivAt_framed_twice_crossing_length Q Y X M hM hTrA'
  dsimp only at hForward hBack
  rw [← hA,hLenB] at hForward
  rw [← hB,hLenA'] at hBack
  let k := (Matrix.trace ((X*Y)*Z*Y : SL(2,ℝ)).val -
    Matrix.trace ((X*Y)*Y*Z : SL(2,ℝ)).val) / (2*Real.sinh (L/2)*Real.sinh (M/2))
  refine ⟨k,hForward,?_⟩
  have hCycle₁ : Matrix.trace ((Y*Z)*X*Y : SL(2,ℝ)).val =
      Matrix.trace ((X*Y)*Y*Z : SL(2,ℝ)).val := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm (Y.val*Z.val*X.val) Y.val]
    have he : Y.val*(Y.val*Z.val*X.val) = (Y.val*Y.val*Z.val)*X.val := by
      simp only [Matrix.mul_assoc]
    rw [he,Matrix.trace_mul_comm (Y.val*Y.val*Z.val) X.val]
    simp only [Matrix.mul_assoc]
  have hCycle₂ : Matrix.trace ((Y*Z)*Y*X : SL(2,ℝ)).val =
      Matrix.trace ((X*Y)*Z*Y : SL(2,ℝ)).val := by
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    rw [Matrix.trace_mul_comm (Y.val*Z.val*Y.val) X.val]
    simp only [Matrix.mul_assoc]
  have hk : (Matrix.trace ((Y*Z)*X*Y : SL(2,ℝ)).val -
      Matrix.trace ((Y*Z)*Y*X : SL(2,ℝ)).val) /
      (2 * Real.sinh (M/2) * Real.sinh (L/2)) = -k := by
    rw [hCycle₁,hCycle₂]
    dsimp only [k]
    ring
  rw [hk] at hBack
  have hCurve : (fun t : ℝ => translationLength
      ((Q*diagonal t*Q⁻¹)*X*(Q*diagonal t*Q⁻¹)⁻¹*Y)) =
      (fun t : ℝ => translationLength (Y*(Q*diagonal t*Q⁻¹)*X*(Q*diagonal t*Q⁻¹)⁻¹)) := by
    funext t
    rw [show (Q*diagonal t*Q⁻¹)*X*(Q*diagonal t*Q⁻¹)⁻¹*Y =
      Y⁻¹*(Y*(Q*diagonal t*Q⁻¹)*X*(Q*diagonal t*Q⁻¹)⁻¹)*(Y⁻¹)⁻¹ by group,
      translationLength_conjugate]
  rw [hCurve]
  exact hBack

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.RootedHolonomy.PositiveFrame (project)

/-- The crossing derivative reciprocity for original PSL words is
independent of individual signs in the SL lifts of the three boundary
holonomies. One common central boundary lift fixes the other two. -/
theorem actual_four_holed_PSL_twist_length_reciprocity
    (X Y Z : PSL2) (P Q : SL(2,ℝ)) (L M : ℝ) (hL : 0 < L) (hM : 0 < M)
    (hA : X*Y = physicalAxisTranslation P L) (hB : Y*Z = physicalAxisTranslation Q M) :
    ∃ k : ℝ,
      HasDerivAt (fun t : ℝ => physicalLength
        (Y * physicalAxisTranslation P t * Z * (physicalAxisTranslation P t)⁻¹)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength
        (physicalAxisTranslation Q t * X * (physicalAxisTranslation Q t)⁻¹ * Y)) (-k) 0 := by
  obtain ⟨Y₀,hY⟩ := QuotientGroup.mk_surjective Y
  change project Y₀ = Y at hY
  let X₀ := (P * diagonal L * P⁻¹) * Y₀⁻¹
  let Z₀ := Y₀⁻¹ * (Q * diagonal M * Q⁻¹)
  have hX : project X₀ = X := by
    change project ((P*diagonal L*P⁻¹) * Y₀⁻¹) = X
    rw [map_mul,map_inv,hY]
    change physicalAxisTranslation P L * Y⁻¹ = X
    rw [← hA,mul_inv_cancel_right]
  have hZ : project Z₀ = Z := by
    change project (Y₀⁻¹ * (Q*diagonal M*Q⁻¹)) = Z
    rw [map_mul,map_inv,hY]
    change Y⁻¹ * physicalAxisTranslation Q M = Z
    rw [← hB,inv_mul_cancel_left]
  have hA₀ : X₀*Y₀ = P*diagonal L*P⁻¹ := by dsimp [X₀]; group
  have hB₀ : Y₀*Z₀ = Q*diagonal M*Q⁻¹ := by dsimp [Z₀]; group
  obtain ⟨k,h₁,h₂⟩ := actual_four_holed_twist_length_reciprocity X₀ Y₀ Z₀ P Q L M hL hM hA₀ hB₀
  have hPhysical (S : SL(2,ℝ)) : translationLength S = physicalLength (project S) := rfl
  have hF (T : SL(2,ℝ)) (t : ℝ) : project (T*diagonal t*T⁻¹) = physicalAxisTranslation T t := rfl
  refine ⟨k,?_ ,?_⟩
  · simpa only [hPhysical,map_mul,map_inv,hF,hX,hY,hZ] using h₁
  · simpa only [hPhysical,map_mul,map_inv,hF,hX,hY,hZ] using h₂

/-- On two literal original separating cut words (xy) and (yz), the
first variations of the crossed physical cuffs are opposite for the
actual twist families. The common word (y) is fixed in both cuts. -/
theorem actual_four_holed_separating_twist_length_reciprocity
    {R : CofiniteSurfaceGroup} {a b : PSLAxis R.val} (D : CutSides a) (E : CutSides b)
    (rho : Representation R) (tauA tauB : ℝ → Representation R)
    (P Q : SL(2,ℝ)) (hP : NormalizesImageAxis rho a.deck P)
    (hQ : NormalizesImageAxis rho b.deck Q)
    (hTwA : ∀ t : ℝ, ∃ F : SL(2,ℝ), SeparatingTwistRelation D rho (tauA t) F t)
    (hTwB : ∀ t : ℝ, ∃ F : SL(2,ℝ), SeparatingTwistRelation E rho (tauB t) F t)
    (x y z : Deck R.val) (hxy : x*y = a.deck) (hyz : y*z = b.deck)
    (hyA : y ∈ componentStabilizer a D.left) (hzA : z ∈ componentStabilizer a D.right)
    (hyB : y ∈ componentStabilizer b E.left) (hxB : x ∈ componentStabilizer b E.right) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength ((tauA t).hom b.deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).hom a.deck)) (-k) 0 := by
  have hA : rho.hom x * rho.hom y = physicalAxisTranslation P (physicalLength (rho.hom a.deck)) := by
    rw [← map_mul,hxy]
    exact hP.2
  have hB : rho.hom y * rho.hom z = physicalAxisTranslation Q (physicalLength (rho.hom b.deck)) := by
    rw [← map_mul,hyz]
    exact hQ.2
  obtain ⟨k,h₁,h₂⟩ := actual_four_holed_PSL_twist_length_reciprocity
    (rho.hom x) (rho.hom y) (rho.hom z) P Q _ _ hP.1 hQ.1 hA hB
  have hWordA (t : ℝ) : (tauA t).hom b.deck =
      rho.hom y * physicalAxisTranslation P t * rho.hom z * (physicalAxisTranslation P t)⁻¹ := by
    obtain ⟨F,hF⟩ := hTwA t
    have hy := hF.2.1 (⟨y,hyA⟩ : componentStabilizer a D.left)
    have hz := hF.2.2 (⟨z,hzA⟩ : componentStabilizer a D.right)
    change (tauA t).hom y = rho.hom y at hy
    change (tauA t).hom z = physicalAxisTranslation F t * rho.hom z *
      (physicalAxisTranslation F t)⁻¹ at hz
    have hFrame := actual_twist_translation_eq_of_normalizations F P _ hP.1
      (hF.1.2.symm.trans hP.2) t
    rw [← hyz,map_mul,hy,hz,hFrame]
    group
  have hWordB (t : ℝ) : (tauB t).hom a.deck =
      physicalAxisTranslation Q t * rho.hom x * (physicalAxisTranslation Q t)⁻¹ * rho.hom y := by
    obtain ⟨F,hF⟩ := hTwB t
    have hx := hF.2.2 (⟨x,hxB⟩ : componentStabilizer b E.right)
    have hy := hF.2.1 (⟨y,hyB⟩ : componentStabilizer b E.left)
    change (tauB t).hom x = physicalAxisTranslation F t * rho.hom x *
      (physicalAxisTranslation F t)⁻¹ at hx
    change (tauB t).hom y = rho.hom y at hy
    have hFrame := actual_twist_translation_eq_of_normalizations F Q _ hQ.1
      (hF.1.2.symm.trans hQ.2) t
    rw [← hxy,map_mul,hx,hy,hFrame]
  exact ⟨k,(funext fun t => congrArg physicalLength (hWordA t)) ▸ h₁,
    (funext fun t => congrArg physicalLength (hWordB t)) ▸ h₂⟩

private theorem bordered_physical_twist_cut_side_readout
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D : ReferencePants R P g) (i : Fin (WP.V5.Local.Statements.pantsDimension g n))
    (rho tau : BorderedWP.MarkedRepresentation P L) (t : ℝ)
    (hTw : BorderedWP.PhysicalTwistRelation D i rho tau t) :
    ∃ F : SL(2,ℝ), SeparatingTwistRelation (D.sides i) rho.val tau.val F t := by
  obtain ⟨F,h | h⟩ := hTw
  · exact ⟨F,h.2⟩
  · obtain ⟨S,_,hTw⟩ := h
    exact ⟨F,cut_side_readout_of_nonseparatingTwistRelation S rho.val tau.val F t hTw⟩

/-- The reciprocal length derivative for the actual bordered FN operation
on a four-holed support uses the original physical twists on both cuffs.
Each cuff may be separating or nonseparating in the ambient surface. -/
theorem actual_four_holed_bordered_twist_length_reciprocity
    {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n} {L : Fin n → ℝ}
    (D E : ReferencePants R P₀ g) (i j : Fin (WP.V5.Local.Statements.pantsDimension g n))
    (rho : BorderedWP.MarkedRepresentation P₀ L) (tauA tauB : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (P Q : SL(2,ℝ)) (hP : NormalizesImageAxis rho.val (D.axis i).deck P)
    (hQ : NormalizesImageAxis rho.val (E.axis j).deck Q)
    (hTwA : ∀ t, BorderedWP.PhysicalTwistRelation D i rho (tauA t) t)
    (hTwB : ∀ t, BorderedWP.PhysicalTwistRelation E j rho (tauB t) t)
    (x y z : Deck R.val) (hxy : x*y = (D.axis i).deck) (hyz : y*z = (E.axis j).deck)
    (hyA : y ∈ componentStabilizer (D.axis i) (D.sides i).left)
    (hzA : z ∈ componentStabilizer (D.axis i) (D.sides i).right)
    (hyB : y ∈ componentStabilizer (E.axis j) (E.sides j).left)
    (hxB : x ∈ componentStabilizer (E.axis j) (E.sides j).right) :
    ∃ k : ℝ, HasDerivAt (fun t : ℝ => physicalLength ((tauA t).val.hom (E.axis j).deck)) k 0 ∧
      HasDerivAt (fun t : ℝ => physicalLength ((tauB t).val.hom (D.axis i).deck)) (-k) 0 := by
  exact actual_four_holed_separating_twist_length_reciprocity (D.sides i) (E.sides j)
    rho.val (fun t => (tauA t).val) (fun t => (tauB t).val) P Q hP hQ
    (fun t => bordered_physical_twist_cut_side_readout D i rho (tauA t) t (hTwA t))
    (fun t => bordered_physical_twist_cut_side_readout E j rho (tauB t) t (hTwB t))
    x y z hxy hyz hyA hzA hyB hxB

#print axioms hasDerivAt_framed_twice_crossing_length
#print axioms actual_four_holed_twist_length_reciprocity
#print axioms actual_four_holed_PSL_twist_length_reciprocity
#print axioms actual_four_holed_separating_twist_length_reciprocity
#print axioms actual_four_holed_bordered_twist_length_reciprocity

end WP.V5.BoundaryRelabelProposal
