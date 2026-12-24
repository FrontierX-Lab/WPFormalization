import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualCuffDeformationPeripherals
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ContinuousAxialPhysicalTranslation
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.DeckParabolicCharacterization

/-! The fixed original stable letter of a physical HNN cuff is a primitive
nonperipheral tracer. Its true length has the axial one-crossing profile. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups Matrix Pointwise

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BasedCarrier
open WP.V5.Local.ConformalWitness.ScreenedFiniteCap (parabolic_iff_not_axial_of_deck)
open WP.V5.RootedHolonomy.PositiveFrame
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicCollar (diagonal_val)

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P₀ : PeripheralSystem R.val n}
  (E : ReferencePants R P₀ g) (i : Fin (pantsDimension g n))

local notation "Γ" => R.val
local notation "a" => (E.axis i)
local notation "D" => (E.sides i)

/-- The exact edge-exponent homomorphism of the original HNN cut vanishes
on every labelled cusp and takes the actual stable letter to one. -/
theorem original_stable_letter_exponent (S : NonseparatingSides D) :
    ∃ F : Deck Γ →* Multiplicative ℤ, F S.stableLetter = Multiplicative.ofAdd 1 ∧
      ∀ j, F (P₀.generator j) = 1 := by
  obtain hSep | ⟨T,hT⟩ := E.presentation i
  · exact (hSep.1 S.stableLetter S.sideImage).elim
  let G := Multiplicative ℤ
  let m : componentStabilizer a (D).left →* G := 1
  let one : G := Multiplicative.ofAdd 1
  obtain ⟨F,⟨hF,hL⟩,_⟩ := hT G m one (fun e => by
    change one⁻¹ * 1 * one = 1
    simp)
  have hR (x : Deck Γ) (hx : x ∈ componentStabilizer a (D).right) : F x = 1 := by
    let y := T.stableLetter⁻¹*x*T.stableLetter
    have hy : y ∈ componentStabilizer a (D).left := by
      change y • FN.componentRegion a (D).left = FN.componentRegion a (D).left
      have hMove : T.stableLetter • FN.componentRegion a (D).left =
          FN.componentRegion a (D).right :=
        T.sideImage
      have hk : x • FN.componentRegion a (D).right = FN.componentRegion a (D).right := hx
      rw [show y = T.stableLetter⁻¹*x*T.stableLetter from rfl,mul_smul,mul_smul,hMove,hk,
        ←hMove,inv_smul_smul]
    have hY : F y = 1 := hL ⟨y,hy⟩
    have he : x = T.stableLetter*y*T.stableLetter⁻¹ := by dsimp [y]; group
    rw [he,map_mul,map_mul,map_inv,hY,mul_one,mul_inv_cancel]
  have hStable : F S.stableLetter = one := by
    let c := T.stableLetter⁻¹*S.stableLetter
    have hc : c ∈ componentStabilizer a (D).left := by
      change c • FN.componentRegion a (D).left = FN.componentRegion a (D).left
      have hT₀ : T.stableLetter • FN.componentRegion a (D).left = FN.componentRegion a (D).right :=
        T.sideImage
      have hS₀ : S.stableLetter • FN.componentRegion a (D).left = FN.componentRegion a (D).right :=
        S.sideImage
      rw [show c = T.stableLetter⁻¹*S.stableLetter from rfl,mul_smul,hS₀,←hT₀,inv_smul_smul]
    have hC : F c = 1 := hL ⟨c,hc⟩
    have he : S.stableLetter = T.stableLetter*c := by dsimp [c]; group
    rw [he,map_mul,hF,hC,mul_one]
  refine ⟨F,hStable,fun j => ?_⟩
  obtain ⟨d,hd⟩ := original_peripheral_word_conjugates_into_actual_cuff_side P₀ a D (E.simple i) j
  let p := d⁻¹*(P₀.generator j)*d
  have hp : F p = 1 := by
    rcases hd with h | h
    · exact hL ⟨p,h⟩
    · exact hR p h
  have he : P₀.generator j = d*p*d⁻¹ := by dsimp [p]; group
  rw [he,map_mul,map_mul,map_inv,hp,mul_one,mul_inv_cancel]

/-- The same fixed original stable letter is hyperbolic throughout every
labelled marked slice, including when some true cusps have opened. -/
theorem original_stable_letter_image_axial (S : NonseparatingSides D)
    {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P₀ L) :
    IsAxial (rho.val.hom S.stableLetter) := by
  obtain ⟨F,hF,hP⟩ := original_stable_letter_exponent E i S
  have hOne : (Multiplicative.ofAdd (1 : ℤ)) ≠ 1 := by
    intro h
    have he := congrArg Multiplicative.toAdd h
    norm_num at he
  have hNe : rho.val.hom S.stableLetter ≠ 1 := by
    intro h
    have he := rho.property.faithful (h.trans rho.val.hom.map_one.symm)
    exact hOne (hF.symm.trans ((congrArg F he).trans F.map_one))
  let G := BorderedWP.markedImage rho
  have hMem : rho.val.hom S.stableLetter ∈ G.val.group := ⟨S.stableLetter,rfl⟩
  by_contra hAx
  have hPar := (parabolic_iff_not_axial_of_deck G _ hMem hNe).mpr hAx
  obtain ⟨j,d,m,_,_,he⟩ := (rho.property.cusps S.stableLetter).mp hPar
  apply hOne
  rw [←hF,he,map_mul,map_mul,map_zpow,map_inv,hP,one_zpow,mul_one,mul_inv_cancel]

/-- One axial insertion gives the exact actual physical-length profile
of a fixed oriented stable letter for every real twist time. -/
theorem original_stable_letter_length_exponential_profile (S : NonseparatingSides D)
    {L : Fin n → ℝ} (rho : BorderedWP.MarkedRepresentation P₀ L)
    (tau : ℝ → BorderedWP.MarkedRepresentation P₀ L)
    (hTw : ∀ t, BorderedWP.PhysicalTwistRelation E i rho (tau t) t) :
    ∃ k l : ℝ,
      (∀ t : ℝ, 2 < |k * Real.exp (t / 2) + l * Real.exp (-(t / 2))|) ∧
      ∀ t : ℝ, physicalLength ((tau t).val.hom S.stableLetter) =
        2 * Real.arcosh (|k * Real.exp (t / 2) + l * Real.exp (-(t / 2))| / 2) := by
  have h (t : ℝ) : ∃ P : SL(2,ℝ), NonseparatingTwistRelation S rho.val (tau t).val P t := by
    obtain ⟨P,hSep | hNonsep⟩ := hTw t
    · exact (hSep.1.1 S.stableLetter S.sideImage).elim
    · obtain ⟨T,_,hT⟩ := hNonsep
      exact ⟨P,nonseparatingTwistRelation_change_stableLetter T S rho.val (tau t).val P t hT⟩
  obtain ⟨P,hP⟩ := h 0
  obtain ⟨M,hM⟩ := QuotientGroup.mk_surjective (rho.val.hom S.stableLetter)
  let N := P⁻¹*M*P
  have hProj : projectInFrame P N = rho.val.hom S.stableLetter := by
    change project (P * N * P⁻¹) = _
    have he : P * N * P⁻¹ = M := by dsimp [N]; group
    rw [he]
    exact hM
  let W (t : ℝ) := diagonal t*N
  have hWord (t : ℝ) : projectInFrame P (W t) = (tau t).val.hom S.stableLetter := by
    obtain ⟨Q,hQ⟩ := h t
    have hFrame := actual_twist_translation_eq_of_normalizations Q P
      (physicalLength (rho.val.hom (a).deck)) hP.1.1 (hQ.1.2.symm.trans hP.1.2) t
    rw [hQ.2.2,hFrame,show W t = diagonal t*N from rfl,map_mul,hProj]
    rfl
  have hTrace (t : ℝ) : Matrix.trace (W t).val =
      N 0 0 * Real.exp (t / 2) + N 1 1 * Real.exp (-(t / 2)) := by
    simp [W,Matrix.trace,Fin.sum_univ_two,Matrix.vecMul,dotProduct,diagonal_val,
      Real.exp_neg,mul_comm]
  have hHyper (t : ℝ) : 2 < |Matrix.trace (W t).val| := by
    have hAx := original_stable_letter_image_axial E i S (tau t)
    rw [←hWord] at hAx
    change IsAxial (project (P*W t*P⁻¹)) at hAx
    have hTrace₀ := (isAxial_mk_iff (P*W t*P⁻¹)).mp hAx
    rwa [trace_conjugate] at hTrace₀
  refine ⟨N 0 0,N 1 1,fun t => hTrace t ▸ hHyper t,fun t => ?_⟩
  rw [←hWord]
  change translationLength (P*W t*P⁻¹) = _
  rw [translationLength_conjugate,translationLength_eq_traceLength _ (hHyper t),traceLength,hTrace]

end WP.V5.BoundaryRelabelProposal
