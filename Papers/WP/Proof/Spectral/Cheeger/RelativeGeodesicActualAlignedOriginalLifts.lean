import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicActualSmoothInteriorGeodesic
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSeparatedCutReturn
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Align each literal immersed interface with the shared original
primitive deck, recording any reversal of its written parameter. -/

noncomputable section
set_option autoImplicit false
open Function Set
open scoped ContDiff MatrixGroups UpperHalfPlane
open WP.Geometry.HyperbolicModel ConvexDomain PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FreeLoops WP.Geometry.HyperbolicModel.Axial
open WP.External.ShortLoopStraighteningGeometry WP.Topology.SimpleLoopPrimitive

namespace WP.Spectral.RelativeGeodesic

variable {Γ : Subgroup SL(2, ℝ)} [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] {C : Set ℍ}

local notation "π" => OrbitSurface.projection Γ

omit [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] in
private theorem normalize_original_regular_deck
    (p : ℝ → ℍ) (hp : ContDiff ℝ ∞ (fun t => (p t : ℂ)))
    (hpReg : ∀ t, deriv (fun s => (p s : ℂ)) t ≠ 0)
    (η γ d : Γ) (hConj : η = d * γ * d⁻¹) (hDeck : ∀ t, p (t+1) = η • p t) :
    ∃ q : ℝ → ℍ, (∀ t, π (q t) = π (p t)) ∧ ContDiff ℝ ∞ (fun t => (q t : ℂ)) ∧
      (∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0) ∧ ∀ t, q (t+1) = γ • q t := by
  let q (t : ℝ) := d⁻¹ • p t
  obtain ⟨hq,hqReg⟩ := contDiff_regular_actual_mobius_lift ((d⁻¹ : Γ) : SL(2, ℝ)) p hp hpReg
  refine ⟨q,fun t => OrbitSurface.projection_smul Γ d⁻¹ (p t),hq,hqReg,?_⟩
  intro t
  change d⁻¹ • p (t+1) = γ • (d⁻¹ • p t)
  rw [hDeck,← mul_smul,← mul_smul,hConj]
  have he : d⁻¹ * (d * γ * d⁻¹) = γ * d⁻¹ := by group
  rw [he]

/-- A literal regular original interface in a given primitive class has a
global lift with that common deck. A recorded reversal allows the old
unoriented curve to be recovered pointwise with its exact written parameter. -/
theorem exists_actual_aligned_regular_lift_of_primitive_representative
    (f : ClosedLoop (Space Γ C)) (hf : f.Simple) (hSmooth : smoothClosedLoop Γ C f)
    (c : Classes.Primitive Γ)
    (hRep : (primitiveLoop Γ (Classes.representative Γ c)).UnorientedFreelyHomotopic (closedPieceLoopInOrbit f)) :
    let γ := (deckEquiv Γ).symm (Classes.representative Γ c).deck
    ∃ (q : ℝ → ℍ) (reverse : Bool),
      ContDiff ℝ ∞ (fun t => (q t : ℂ)) ∧
      (∀ t, deriv (fun s => (q s : ℂ)) t ≠ 0) ∧
      (∀ t, q (t+1) = γ • q t) ∧
      (∀ t : unitInterval, π (q (if reverse then -t.val else t.val)) = (f.map t).val) ∧
      InjOn (π ∘ q) (Ico (0 : ℝ) 1) ∧ range (π ∘ q) = (closedPieceLoopInOrbit f).trace := by
  let u := Classes.representative Γ c
  let γ := (deckEquiv Γ).symm u.deck
  let f₀ := closedPieceLoopInOrbit f
  have hf₀ : f₀.Simple := by
    intro a ha b hb he
    exact hf ha hb (Subtype.ext he)
  obtain ⟨p,η,hp,hReg,hProj,hEta⟩ := smoothClosedLoop_exists_smooth_regular_deck_lift Γ f hSmooth
  have hpCont : Continuous p := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hp.continuous
  let L : C(unitInterval, ℍ) := ⟨fun t => p t.val,hpCont.comp continuous_subtype_val⟩
  have hL : π ∘ L = f₀.map := funext hProj
  have hLEnd : L 1 = (η : SL(2, ℝ)) • L 0 := by
    change p 1 = η • p 0
    simpa only [zero_add] using hEta 0
  have hpSimple : InjOn (π ∘ p) (Ico (0 : ℝ) 1) := by
    intro a ha b hb he
    let a' : unitInterval := ⟨a,⟨ha.1,ha.2.le⟩⟩
    let b' : unitInterval := ⟨b,⟨hb.1,hb.2.le⟩⟩
    exact congrArg Subtype.val (hf₀ (show a' ∈ Ico 0 1 from ha) (show b' ∈ Ico 0 1 from hb)
      ((hProj a').symm.trans (he.trans (hProj b'))))
  have hTrace : range (π ∘ p) = f₀.trace := original_lift_projected_trace_eq f₀ p hProj η hEta
  have hSameRange (q : ℝ → ℍ) (h : ∀ t, π (q t) = π (p t)) : range (π ∘ q) = f₀.trace := by
    rw [← hTrace]
    exact congrArg range (funext h)
  obtain ⟨d,hC | hC⟩ := conjugateOrInverse_of_unorientedFreelyHomotopic Γ _ f₀ hRep
    (primitiveLift Γ u) L rfl hL γ η (primitiveLift_endpoints Γ u) hLEnd
  · obtain ⟨q,hqProj,hq,hqReg,hqDeck⟩ := normalize_original_regular_deck p hp hReg η γ d hC hEta
    refine ⟨q,false,hq,hqReg,hqDeck,fun t => (hqProj t.val).trans (hProj t),?_,hSameRange q hqProj⟩
    rw [show π ∘ q = π ∘ p from funext hqProj]
    exact hpSimple
  · let p' (t : ℝ) := p (-t)
    have hp' : ContDiff ℝ ∞ (fun t => (p' t : ℂ)) := hp.comp contDiff_neg
    have hReg' (t : ℝ) : deriv (fun s => (p' s : ℂ)) t ≠ 0 := by
      change deriv (fun s => (p (-s) : ℂ)) t ≠ 0
      rw [deriv_comp_neg (f := fun s : ℝ => (p s : ℂ)),neg_ne_zero]
      exact hReg (-t)
    have hDeck' (t : ℝ) : p' (t+1) = η⁻¹ • p' t := by
      have he := hEta (-(t+1))
      rw [show -(t+1)+1 = -t by ring] at he
      change p (-(t+1)) = η⁻¹ • p (-t)
      rw [he,inv_smul_smul]
    have hC' : η⁻¹ = d * γ * d⁻¹ := by rw [hC]; group
    obtain ⟨q,hqProj,hq,hqReg,hqDeck⟩ := normalize_original_regular_deck p' hp' hReg' η⁻¹ γ d hC' hDeck'
    have hShortInj : InjOn (π ∘ q) (Ico (0 : ℝ) 1) := by
      intro a ha b hb he
      have hShort : max (-a) (-b) < min (-a) (-b) + 1 := by
        rcases le_total a b with hab | hba
        · rw [max_eq_left (neg_le_neg hab),min_eq_right (neg_le_neg hab)]
          linarith only [ha.1,hb.2]
        · rw [max_eq_right (neg_le_neg hba),min_eq_left (neg_le_neg hba)]
          linarith only [hb.1,ha.2]
      have hInj := (original_short_arc_projection_and_deck_disjointness f₀ hf₀ p hProj η hEta hShort).1
      have hEq : (π ∘ p) (-a) = (π ∘ p) (-b) := (hqProj a).symm.trans (he.trans (hqProj b))
      exact neg_injective (hInj ⟨min_le_left _ _,le_max_left _ _⟩ ⟨min_le_right _ _,le_max_right _ _⟩ hEq)
    have hqTrace : range (π ∘ q) = f₀.trace := by
      rw [← hTrace]
      apply Subset.antisymm
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,(hqProj t).symm⟩
      · rintro _ ⟨t,rfl⟩
        exact ⟨-t,by simpa only [Function.comp_apply,p',neg_neg] using hqProj (-t)⟩
    refine ⟨q,true,hq,hqReg,hqDeck,?_,hShortInj,hqTrace⟩
    intro t
    simpa only [Bool.true_eq,ite_true,p',neg_neg] using (hqProj (-t.val)).trans (by
      change π (p (- -t.val)) = (f.map t).val
      rw [neg_neg]
      exact hProj t)

end WP.Spectral.RelativeGeodesic
